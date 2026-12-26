import OMAReductions.R_mo_424953_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Function Set MeasureTheory Module Topology
open scoped InnerProductSpace
open scoped Manifold ContDiff

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

namespace OMA.R_mo_424953_R1_H3_R1_H3_R1

private theorem image_null_of_small_dimension
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [Measure.IsAddHaarMeasure μ] {f : V → W} {s : Set V}
    (hf : ContDiffOn ℝ 1 f s) (h : finrank ℝ V < finrank ℝ W) :
    μ (f '' s) = 0 := by
  obtain ⟨i, hi⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := V) (M' := W)).mp h.le
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let p := r.toContinuousLinearMap
  have hsurj : Surjective p := fun x => ⟨i x, DFunLike.congr_fun hr x⟩
  have hnot : ¬ Injective p := fun hp =>
    h.not_ge (r.finrank_le_finrank_of_injective hp)
  have hdiff (x : W) (hx : x ∈ p ⁻¹' s) :
      HasFDerivWithinAt (f ∘ p) ((fderivWithin ℝ f s (p x)).comp p) (p ⁻¹' s) x :=
    ((hf.differentiableOn (by decide) _ hx).hasFDerivWithinAt).comp x
      p.hasFDerivAt.hasFDerivWithinAt (fun _ hy => hy)
  have hdet (x : W) :
      ((fderivWithin ℝ f s (p x)).comp p).det = 0 := by
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot, Ne,
      LinearMap.ker_eq_bot]
    exact fun hinj => hnot (Injective.of_comp hinj)
  have hnull := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    hdiff (fun x _ => hdet x)
  rwa [image_comp, hsurj.image_preimage] at hnull

/-- A smooth image of lower dimension is Haar null. -/
theorem range_null_of_small_dimension
    {V W H X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [Measure.IsAddHaarMeasure μ]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] [SecondCountableTopology X]
    {f : X → W} (hf : ContMDiff I 𝓘(ℝ, W) 1 f)
    (h : finrank ℝ V < finrank ℝ W) :
    μ (range f) = 0 := by
  classical
  obtain ⟨t, ht, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : X => (chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  let : Countable t := ht.to_subtype
  let U (x : t) := (extChartAt I x.val).target
  let g (x : t) := f ∘ (extChartAt I x.val).symm
  have hnull (x : t) : μ (g x '' U x) = 0 :=
    image_null_of_small_dimension μ
      (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x.val)).contDiffOn h
  have hsub : range f ⊆ ⋃ x : t, g x '' U x := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ ⋃ x ∈ t, (chartAt H x).source := by rw [hcover]; trivial
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
    have hy' : y ∈ (extChartAt I x).source := by simpa only [extChartAt_source] using hy
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, extChartAt I x y, (extChartAt I x).map_source hy',
      congrArg f ((extChartAt I x).left_inv hy')⟩
  exact measure_mono_null hsub (measure_iUnion_null hnull)


/-- Project along a fixed nonzero vector. -/
theorem quotient_projection {n : ℕ} {z : E (n + 1)} (hz : z ≠ 0) :
    ∃ p : E (n + 1) →L[ℝ] E n, p.ker = ℝ ∙ z := by
  let L := ℝ ∙ z
  have hdim : finrank ℝ (E (n + 1) ⧸ L) = finrank ℝ (E n) := by
    have heq := L.finrank_quotient_add_finrank
    rw [show finrank ℝ L = 1 from finrank_span_singleton hz, finrank_euclideanSpace_fin] at heq
    rw [finrank_euclideanSpace_fin]
    omega
  let e : (E (n + 1) ⧸ L) ≃ₗ[ℝ] E n := LinearEquiv.ofFinrankEq _ _ hdim
  let p := (e.toLinearMap.comp L.mkQ).toContinuousLinearMap
  refine ⟨p, ?_⟩
  ext y
  change e (L.mkQ y) = 0 ↔ y ∈ L
  rw [← map_zero e, e.injective.eq_iff]
  exact Submodule.Quotient.mk_eq_zero _

private theorem norm_normalize {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : V} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

set_option maxHeartbeats 1000000 in
private theorem compress_line {M : Type} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold 𝓘(ℝ, E 2) ∞ M] [SecondCountableTopology M] [Nonempty M]
    {n : ℕ} (hn : 3 ≤ n) {v : M → E (n + 1)}
    (hv : ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E (n + 1)) ∞ v) (hv0 : ∀ x, v x ≠ 0) :
    ∃ A : M → E (n + 1) →L[ℝ] E n,
      ContMDiff 𝓘(ℝ, E 2) 𝓘(ℝ, E (n + 1) →L[ℝ] E n) ∞ A ∧
        ∀ x, (A x).ker = ℝ ∙ v x := by
  let I := 𝓘(ℝ, E 2)
  let W := E (n + 1)
  let J := 𝓘(ℝ, W)
  let cone : M × ℝ → W := fun p => p.2 • v p.1
  have hcone : ContMDiff (I.prod 𝓘(ℝ)) J 1 cone :=
    (contMDiff_snd.smul (hv.comp contMDiff_fst)).of_le (by simp)
  have hnull : volume (range cone) = 0 := range_null_of_small_dimension volume hcone (by
    rw [finrank_euclideanSpace_fin, Module.finrank_prod, finrank_euclideanSpace_fin,
      Module.finrank_self]
    omega)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ range cone := by
    by_contra! h
    rw [eq_univ_of_forall h] at hnull
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' hnull
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hz0 : z ≠ 0 := fun h => hz ⟨(x₀, 0), by simp [cone, h]⟩
  let q : W := ‖z‖⁻¹ • z
  have hq : ‖q‖ = 1 := norm_normalize hz0
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hq
  have hqv (x : M) : q ∉ ℝ ∙ v x := by
    rintro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    apply hz
    refine ⟨(x, ‖z‖ * c), ?_⟩
    change (‖z‖ * c) • v x = z
    rw [← smul_smul, hc, show q = ‖z‖⁻¹ • z from rfl, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0), one_smul]
  let u (x : M) : W := v x - ‖v x‖ • q
  have hu0 (x : M) : u x ≠ 0 := by
    intro hh
    have he : ‖v x‖ • q = v x := (sub_eq_zero.mp hh).symm
    apply hqv x
    refine Submodule.mem_span_singleton.mpr ⟨‖v x‖⁻¹, ?_⟩
    calc
      ‖v x‖⁻¹ • v x = ‖v x‖⁻¹ • (‖v x‖ • q) := congrArg _ he.symm
      _ = q := by rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv0 x)), one_smul]
  have hsv : ContMDiff I 𝓘(ℝ) ∞ (fun x => ‖v x‖) :=
    fun x => (contDiffAt_norm ℝ (hv0 x)).contMDiffAt.comp x (hv x)
  have hu : ContMDiff I J ∞ u := hv.sub (hsv.smul contMDiff_const)
  let R (x : M) := (ℝ ∙ u x)ᗮ.reflection
  have hR (x : M) : R x (v x) = ‖v x‖ • q :=
    Submodule.reflection_sub (by rw [norm_smul, Real.norm_eq_abs, abs_norm, hq, mul_one])
  have hRs : ContMDiff I 𝓘(ℝ, W →L[ℝ] W) ∞
      (fun x => (R x).toContinuousLinearEquiv.toContinuousLinearMap) := by
    let b : M → W →L[ℝ] W :=
      fun x => ContinuousLinearMap.smulRightL ℝ W W (innerSL ℝ (u x)) (u x)
    have hinner : ContMDiff I 𝓘(ℝ, W →L[ℝ] ℝ) ∞ (fun x => innerSL ℝ (u x)) :=
      (innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ).contDiff.contMDiff.comp hu
    have hb : ContMDiff I 𝓘(ℝ, W →L[ℝ] W) ∞ b :=
      ((ContinuousLinearMap.smulRightL ℝ W W).contDiff.contMDiff.comp hinner).clm_apply hu
    have hd : ContMDiff I 𝓘(ℝ) ∞ (fun x => 2 / ‖u x‖ ^ 2) :=
      contMDiff_const.div₀
        ((contDiff_norm_sq ℝ (E := W)).contMDiff.comp hu)
        (fun x => pow_ne_zero _ (norm_ne_zero_iff.mpr (hu0 x)))
    have hs : ContMDiff I 𝓘(ℝ, W →L[ℝ] W) ∞
        (fun x => ContinuousLinearMap.id ℝ W - (2 / ‖u x‖ ^ 2 : ℝ) • b x) :=
      contMDiff_const.sub (hd.smul hb)
    apply hs.congr
    intro x
    apply ContinuousLinearMap.ext
    intro y
    change R x y = y - (2 / ‖u x‖ ^ 2 : ℝ) • (⟪u x, y⟫_ℝ • u x)
    rw [show R x y = -((ℝ ∙ u x).reflection y) from
      Submodule.reflection_orthogonal_apply _ _,
      Submodule.reflection_singleton_apply, neg_sub]
    congr 1
    first
    | change (2 : ℝ) • (⟪u x, y⟫_ℝ / ‖u x‖ ^ 2) • u x =
        (2 / ‖u x‖ ^ 2 : ℝ) • ⟪u x, y⟫_ℝ • u x
    | rw [two_nsmul, ← two_smul ℝ]
    rw [smul_smul, smul_smul]
    congr 1
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    ring
  obtain ⟨p, hp⟩ := quotient_projection hq0
  let A (x : M) := p.comp (R x).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨A, contMDiff_const.clm_comp hRs, fun x => ?_⟩
  ext y
  change R x y ∈ p.ker ↔ y ∈ ℝ ∙ v x
  rw [hp]
  constructor
  · rintro hy
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hy
    refine Submodule.mem_span_singleton.mpr ⟨a * ‖v x‖⁻¹, (R x).injective ?_⟩
    rw [map_smul, hR, ← ha, smul_smul, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv0 x)), mul_one]
  · rintro hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, hR, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self q)

private noncomputable abbrev I₂ := 𝓘(ℝ, E 2)

private def HasSmoothImmersion (M : Type) [TopologicalSpace M] [ChartedSpace (E 2) M]
    (n : ℕ) : Prop :=
  ∃ g : M → E n, ContMDiff I₂ 𝓘(ℝ, E n) ∞ g ∧
    ∀ x, Injective (mfderiv I₂ 𝓘(ℝ, E n) g x)

private theorem formal_compression {M : Type} [TopologicalSpace M] [ChartedSpace (E 2) M]
    [IsManifold I₂ ∞ M] [SecondCountableTopology M] [Nonempty M]
    {f : M → E 5} (hf : ContMDiff I₂ 𝓘(ℝ, E 5) ∞ f)
    {v w : M → E 5} (hv : ContMDiff I₂ 𝓘(ℝ, E 5) ∞ v)
    (hw : ContMDiff I₂ 𝓘(ℝ, E 5) ∞ w)
    (htrans : ∀ (x : M) (u : TangentSpace I₂ x) (a b : ℝ),
      mfderiv I₂ 𝓘(ℝ, E 5) f x u = a • v x + b • w x → u = 0 ∧ a = 0 ∧ b = 0) :
    ∃ F : ∀ x : M, TangentSpace I₂ x →L[ℝ] E 3,
      ContMDiff I₂.tangent 𝓘(ℝ, E 3) ∞ (fun p : TangentBundle I₂ M => F p.1 p.2) ∧
      ∀ x, Injective (F x) := by
  have hv0 (x : M) : v x ≠ 0 := fun he =>
    one_ne_zero ((htrans x 0 1 0 (by simp [he]; rfl)).2.1)
  obtain ⟨P, hP, hPk⟩ := compress_line (n := 4) (by decide) hv hv0
  let w' x := P x (w x)
  have hw'0 (x : M) : w' x ≠ 0 := by
    intro hh
    have hm : w x ∈ (P x).ker := hh
    rw [hPk] at hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    have he := (htrans x 0 a (-1) (by simp [ha]; rfl)).2.2
    norm_num at he
  obtain ⟨Q, hQ, hQk⟩ := compress_line (n := 3) (by decide) (hP.clm_apply hw) hw'0
  let D (x : M) : TangentSpace I₂ x →L[ℝ] E 5 := mfderiv I₂ 𝓘(ℝ, E 5) f x
  let F x := (Q x).comp ((P x).comp (D x))
  refine ⟨F, ?_, fun x => ?_⟩
  · have hproj : ContMDiff I₂.tangent I₂ ∞
        (fun p : TangentBundle I₂ M => p.1) :=
      Bundle.contMDiff_proj (TangentSpace I₂)
    have hD : ContMDiff I₂.tangent 𝓘(ℝ, E 5) ∞
        (fun p : TangentBundle I₂ M => D p.1 p.2) :=
      (contMDiff_snd_tangentBundle_modelSpace (E 5) 𝓘(ℝ, E 5)).comp
        (hf.contMDiff_tangentMap (by simp))
    exact (hQ.comp hproj).clm_apply ((hP.comp hproj).clm_apply hD)
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have hu' : P x (D x u) ∈ (Q x).ker := hu
    rw [hQk] at hu'
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hu'
    have hdiff : D x u - b • w x ∈ (P x).ker := by
      change P x (D x u - b • w x) = 0
      rw [map_sub, map_smul, ← hb]
      exact sub_self _
    rw [hPk] at hdiff
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hdiff
    exact (htrans x u a b (eq_add_of_sub_eq ha.symm)).1

/-- Immersion into five-space by projection of a compact Whitney embedding. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold I₂ ∞ M], HasSmoothImmersion M 5

/-- Two smooth transverse directions along a surface immersion into five-space.
The rank-three normal bundle has second Stiefel-Whitney class
w₂(ν) = w₂(TM) + w₁(TM)², which vanishes for closed surfaces. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold I₂ ∞ M]
    (f : M → E 5), ContMDiff I₂ 𝓘(ℝ, E 5) ∞ f →
    (∀ x, Injective (mfderiv I₂ 𝓘(ℝ, E 5) f x)) →
    ∃ v w : M → E 5, ContMDiff I₂ 𝓘(ℝ, E 5) ∞ v ∧ ContMDiff I₂ 𝓘(ℝ, E 5) ∞ w ∧
      ∀ (x : M) (u : TangentSpace I₂ x) (a b : ℝ),
        mfderiv I₂ 𝓘(ℝ, E 5) f x u = a • v x + b • w x →
        u = 0 ∧ a = 0 ∧ b = 0

/-- The Smale–Hirsch existence theorem for smooth tangent bundle injections into three-space. -/
def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (E 2) M] [IsManifold I₂ ∞ M]
    (F : ∀ x : M, TangentSpace I₂ x →L[ℝ] E 3),
    ContMDiff I₂.tangent 𝓘(ℝ, E 3) ∞ (fun p : TangentBundle I₂ M => F p.1 p.2) →
    (∀ x, Injective (F x)) → HasSmoothImmersion M 3

theorem main : H1 → H2 → H3 → OMA.R_mo_424953_R1_H3_R1.H3 := by
  intro h1 h2 h3 M _ _ _ _ _ _ _
  obtain ⟨f, hf, hi⟩ := h1 M
  obtain ⟨v, w, hv, hw, ht⟩ := h2 M f hf hi
  obtain ⟨F, hF, hiF⟩ := formal_compression hf hv hw ht
  exact h3 M F hF hiF

end OMA.R_mo_424953_R1_H3_R1_H3_R1
