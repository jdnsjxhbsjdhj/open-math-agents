import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H1
open MeasureTheory Set Metric
open scoped Topology ContDiff ENNReal FourierTransform RealInnerProductSpace
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def graph {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

def Bound {d : ℕ} (p q : ℝ≥0∞) (U : Set (Space d)) (Γ : Space d → Space (d + 1)) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
    ∫⁻ u in U, ‖𝓕 (f : Space (d + 1) → ℂ) (Γ u)‖ₑ ^ q.toReal ≤
      C * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal

noncomputable def Q (d k : ℕ) (u : Space d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, (if (i : ℕ) < k then (1 : ℝ) else -1) * (WithLp.ofLp u i) ^ 2

def Pert {d : ℕ} (E : Space d → ℝ) : Prop :=
  ContDiffOn ℝ ∞ E (ball 0 2) ∧ E 0 = 0 ∧ fderiv ℝ E 0 = 0 ∧
  fderiv ℝ (fderiv ℝ E) 0 = 0 ∧
  ∀ u ∈ ball 0 2, ‖fderiv ℝ (fderiv ℝ E) u‖ ≤ (1 : ℝ) / 10

abbrev Aff (d : ℕ) := Space d ≃ᴬ[ℝ] Space d

private lemma bound_iff {d : ℕ} {p q : ℝ≥0∞} {U : Set (Space d)}
    {Γ : Space d → Space (d + 1)} (hq : 0 < q.toReal) :
    Bound p q U Γ ↔ ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      (∫⁻ u in U, ‖𝓕 (f : Space (d + 1) → ℂ) (Γ u)‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
        ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := by
  constructor
  · rintro ⟨C, hC, hf⟩
    let D := C ^ (1 / q.toReal)
    have hD : D < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hC.ne
    refine ⟨D.toReal + 1, by positivity, fun f => ?_⟩
    have hh := ENNReal.rpow_le_rpow (hf f) (show 0 ≤ 1 / q.toReal by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hq.ne', ENNReal.rpow_one] at hh
    refine hh.trans (show D * _ ≤ ENNReal.ofReal (D.toReal + 1) * _ from ?_)
    gcongr
    change D ≤ ENNReal.ofReal (D.toReal + 1)
    nth_rw 1 [← ENNReal.ofReal_toReal hD.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rintro ⟨C, hC, hf⟩
    refine ⟨(ENNReal.ofReal C) ^ q.toReal,
      ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top, fun f => ?_⟩
    have hh := ENNReal.rpow_le_rpow (hf f) hq.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq.le] at hh

private lemma bound_mono {d : ℕ} {p q : ℝ≥0∞} {s t : Set (Space d)}
    {Γ : Space d → Space (d + 1)} (hst : s ⊆ t) (h : Bound p q t Γ) : Bound p q s Γ := by
  obtain ⟨C, hC, hf⟩ := h
  exact ⟨C, hC, fun f => (lintegral_mono_set hst).trans (hf f)⟩


def Patch {d : ℕ} (φ : Space d → ℝ) (k : ℕ) (x : Space d) (V : Set (Space d)) : Prop :=
  ∃ (E : Space d → ℝ) (a : Aff d) (b : Aff (d + 1)),
    Pert E ∧ a 0 = x ∧ a '' ball 0 (1 / 2) = V ∧
    ∀ u ∈ ball 0 (1 / 2), graph φ (a u) = b (graph (fun y => Q d k y + E y) u)

def H1 : Prop :=
  ∀ (d : ℕ) (p q : ℝ≥0∞) (U : Set (Space d)) (Γ Ψ : Space d → Space (d + 1))
    (a : Aff d) (b : Aff (d + 1)), MeasurableSet U →
    (∀ u ∈ U, Ψ (a u) = b (Γ u)) →
    (Bound p q U Γ ↔ Bound p q (a '' U) Ψ)

-- Fourier restriction under affine changes of coordinates.
private lemma volume_map_equiv {n : ℕ} (A : Space n ≃L[ℝ] Space n) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ Measure.map A volume = c • volume := by
  have hn : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det A.toLinearEquiv).ne_zero
  refine ⟨ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|, ?_, ENNReal.ofReal_lt_top, ?_⟩
  · exact ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero hn))
  · exact Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn

private noncomputable def adjEquiv {n : ℕ} (A : Space n ≃L[ℝ] Space n) :
    Space n ≃L[ℝ] Space n :=
  ContinuousLinearEquiv.equivOfInverse A.toContinuousLinearMap.adjoint
    A.symm.toContinuousLinearMap.adjoint
    (by
      intro x
      have h : A.toContinuousLinearMap ∘L A.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (Space n) := by ext y; simp
      have hx := congrArg (fun T : Space n →L[ℝ] Space n => T.adjoint x) h
      rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hx)
    (by
      intro x
      have h : A.symm.toContinuousLinearMap ∘L A.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (Space n) := by ext y; simp
      have hx := congrArg (fun T : Space n →L[ℝ] Space n => T.adjoint x) h
      rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hx)

private lemma fourier_affine_aux {n : ℕ} (p : ℝ≥0∞)
    (A : Space n ≃L[ℝ] Space n) (b : Space n) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ f : SchwartzMap (Space n) ℂ,
      ∃ g : SchwartzMap (Space n) ℂ,
        (∀ ξ, 𝓕 (g : Space n → ℂ) ξ = 𝓕 (f : Space n → ℂ) (A ξ + b)) ∧
        eLpNorm (g : Space n → ℂ) p volume ≤ K * eLpNorm (f : Space n → ℂ) p volume := by
  obtain ⟨c, hc, hcf, hA⟩ := volume_map_equiv A
  let B := adjEquiv A.symm
  obtain ⟨e, he, hef, hB⟩ := volume_map_equiv B
  refine ⟨c * e ^ (1 / p).toReal, ENNReal.mul_lt_top hcf
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hef.ne), fun f => ?_⟩
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A ((𝓕 f).compSubConstCLM ℂ (-b))
  let g := 𝓕⁻ h
  have hh (y : Space n) : h y = 𝓕 (f : Space n → ℂ) (A y + b) := by simp [h, SchwartzMap.fourier_coe]
  refine ⟨g, fun ξ => ?_, ?_⟩
  · change (𝓕 g : SchwartzMap (Space n) ℂ) ξ = _
    rw [show 𝓕 g = h from FourierTransform.fourier_fourierInv_eq h]
    exact hh ξ
  · have hg (x : Space n) : g x = c.toReal •
        (Real.fourierChar (-⟪b, B x⟫) • f (B x)) := by
      let F : Space n → ℂ := fun y =>
        Real.fourierChar (⟪A.symm y, x⟫) • 𝓕 (f : Space n → ℂ) (y + b)
      have hinner (y : Space n) : ⟪A.symm y, x⟫ = ⟪y, B x⟫ :=
        A.symm.toContinuousLinearMap.adjoint_inner_right y x |>.symm
      calc
        g x = ∫ y, F (A y) := by
          change (𝓕⁻ h : SchwartzMap (Space n) ℂ) x = _
          rw [SchwartzMap.fourierInv_coe]
          simp only [Real.fourierInv_eq, hh, F, ContinuousLinearEquiv.symm_apply_apply]
        _ = ∫ y, F y ∂Measure.map A volume :=
          (A.toHomeomorph.measurableEmbedding.integral_map F).symm
        _ = c.toReal • ∫ y, F y := by rw [hA, integral_smul_measure]
        _ = _ := by
          congr 1
          have hs := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
            (-innerₗ (Space n)) (𝓕 (f : Space n → ℂ)) b) (B x)
          have hs' : (∫ y, Real.fourierChar ⟪y, B x⟫ • (𝓕 (f : Space n → ℂ)) (y + b)) =
            Real.fourierChar (-⟪b, B x⟫) • 𝓕⁻ (𝓕 (f : Space n → ℂ)) (B x) := by
            simpa only [VectorFourier.fourierIntegral, Real.fourierInv_eq, Function.comp_apply,
              LinearMap.neg_apply, innerₗ_apply_apply, neg_neg] using hs
          have hinv : 𝓕⁻ (𝓕 (f : Space n → ℂ)) (B x) = f (B x) := by
            rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
              FourierTransform.fourierInv_fourier_eq]
          simpa only [F, hinner, hinv] using hs'
    have hn : ∀ x, ‖g x‖ₑ = ‖(c.toReal : ℝ) • f (B x)‖ₑ := by
      intro x
      simp only [← ofReal_norm, hg, norm_smul, Circle.norm_smul]
    have hnorm := eLpNorm_congr_enorm_ae (μ := (volume : Measure (Space n))) (p := p)
      (Filter.Eventually.of_forall hn)
    have hm : eLpNorm ((f : Space n → ℂ) ∘ B) p volume =
        e ^ (1 / p).toReal * eLpNorm (f : Space n → ℂ) p volume := by
      rw [← eLpNorm_map_measure f.continuous.aestronglyMeasurable B.continuous.measurable.aemeasurable,
        hB, eLpNorm_smul_measure_of_ne_zero he.ne', smul_eq_mul]
    rw [hnorm]
    change eLpNorm (c.toReal • ((f : Space n → ℂ) ∘ B)) p volume ≤ _
    rw [eLpNorm_const_smul, hm, ← mul_assoc, Real.enorm_eq_ofReal (ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal hcf.ne]

private lemma affine_decomp {n : ℕ} (A : Aff n) :
    ∃ (L : Space n ≃L[ℝ] Space n) (b : Space n), ∀ y, A y = L y + b := by
  refine ⟨A.toAffineEquiv.linear.toContinuousLinearEquiv, A 0, fun y => ?_⟩
  simpa using A.toAffineEquiv.map_vadd (0 : Space n) y

private lemma volume_map_affine {n : ℕ} (A : Aff n) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ Measure.map A volume = c • volume := by
  obtain ⟨L, b, hA⟩ := affine_decomp A
  obtain ⟨c, hc, hcf, hL⟩ := volume_map_equiv L
  refine ⟨c, hc, hcf, ?_⟩
  have ht := measurePreserving_add_right (volume : Measure (Space n)) b
  rw [show (A : Space n → Space n) = (fun x => x + b) ∘ L from funext hA,
    ← Measure.map_map ht.measurable L.continuous.measurable, hL,
    Measure.map_smul, ht.map_eq]

private lemma bound_affine_forward {d : ℕ} {p q : ℝ≥0∞} {U : Set (Space d)}
    {Γ Ψ : Space d → Space (d + 1)} (a : Aff d) (b : Aff (d + 1))
    (hU : MeasurableSet U) (hab : ∀ u ∈ U, Ψ (a u) = b (Γ u))
    (h : Bound p q U Γ) : Bound p q (a '' U) Ψ := by
  obtain ⟨c, hc, hcf, ha⟩ := volume_map_affine a
  obtain ⟨L, b₀, hb⟩ := affine_decomp b
  obtain ⟨K, hK, hg⟩ := fourier_affine_aux p L b₀
  obtain ⟨C, hC, hCbound⟩ := h
  refine ⟨c⁻¹ * (C * K ^ q.toReal),
    ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hc.ne').lt_top
      (ENNReal.mul_lt_top hC (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hK.ne)), fun f => ?_⟩
  obtain ⟨g, hgF, hgN⟩ := hg f
  let F : Space d → ℝ≥0∞ := fun u =>
    ‖𝓕 (f : Space (d + 1) → ℂ) (Ψ u)‖ₑ ^ q.toReal
  have hmap : Measure.map a (volume.restrict U) = c • volume.restrict (a '' U) := by
    have hh := a.toHomeomorph.measurableEmbedding.restrict_map (volume : Measure (Space d)) (a '' U)
    change (Measure.map a volume).restrict (a '' U) = Measure.map a (volume.restrict (a ⁻¹' (a '' U))) at hh
    rw [a.injective.preimage_image] at hh
    rw [← hh,
      ha, Measure.restrict_smul]
  have hfac : c * (∫⁻ u in a '' U, F u) =
      ∫⁻ u in U, ‖𝓕 (g : Space (d + 1) → ℂ) (Γ u)‖ₑ ^ q.toReal := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap]
    change (∫⁻ u, F u ∂Measure.map a.toHomeomorph (volume.restrict U)) = _
    rw [a.toHomeomorph.measurableEmbedding.lintegral_map]
    refine setLIntegral_congr_fun hU fun u hu => ?_
    change F (a u) = _
    simp only [F, hgF, ← hb, hab u hu]
  have hG := hCbound g
  rw [← hfac] at hG
  have hbnd := (ENNReal.rpow_le_rpow (z := q.toReal) hgN ENNReal.toReal_nonneg)
  rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg] at hbnd
  have hle : c⁻¹ * (c * (∫⁻ u in a '' U, F u)) ≤
      c⁻¹ * (C * (K ^ q.toReal * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal)) := by
    have hprod : C * eLpNorm (g : Space (d + 1) → ℂ) p volume ^ q.toReal ≤
        C * (K ^ q.toReal * eLpNorm (f : Space (d + 1) → ℂ) p volume ^ q.toReal) :=
      mul_le_mul' le_rfl hbnd
    exact mul_le_mul' le_rfl (hG.trans hprod)
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc.ne' hcf.ne, one_mul] using hle

private lemma bound_affine : H1 := by
  intro d p q U Γ Ψ a b hU hab
  constructor
  · exact bound_affine_forward a b hU hab
  · intro h
    have hUA : MeasurableSet (a '' U) :=
      a.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hU
    have hi : ∀ y ∈ a '' U, Γ (a.symm y) = b.symm (Ψ y) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [hab u hu, a.symm_apply_apply, b.symm_apply_apply]
    have hh := bound_affine_forward a.symm b.symm hUA hi h
    simpa only [image_image, a.symm_apply_apply, image_id'] using hh

private lemma bound_finite_cover {d : ℕ} {ι : Type*} {p q : ℝ≥0∞}
    {Γ : Space d → Space (d + 1)} {s : Set (Space d)}
    (t : Finset ι) (V : ι → Set (Space d))
    (hcov : s ⊆ ⋃ i ∈ t, V i) (h : ∀ i, Bound p q (V i) Γ) :
    Bound p q s Γ := by
  classical
  choose C hC hf using h
  refine ⟨∑ i ∈ t, C i, ENNReal.sum_lt_top.mpr (fun i _ => hC i), fun f => ?_⟩
  calc
    _ ≤ ∫⁻ u in ⋃ i ∈ t, V i, ‖𝓕 (f : Space (d + 1) → ℂ) (Γ u)‖ₑ ^ q.toReal :=
      lintegral_mono_set hcov
    _ ≤ ∑ i ∈ t, ∫⁻ u in V i, ‖𝓕 (f : Space (d + 1) → ℂ) (Γ u)‖ₑ ^ q.toReal :=
      by
        classical
        clear hcov
        induction t using Finset.induction_on with
        | empty => simp
        | insert i t hi ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
          exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
    _ ≤ ∑ i ∈ t, C i * (eLpNorm (f : Space (d + 1) → ℂ) p volume) ^ q.toReal :=
      Finset.sum_le_sum fun i _ => hf i f
    _ = _ := (Finset.sum_mul _ _ _).symm

def Charts {d : ℕ} (φ : Space d → ℝ) (r : ℝ) (k : ℕ) : Prop :=
  (∃ V, V ⊆ ball (0 : Space d) (r / 2) ∧ Patch φ k 0 V) ∧
    ∀ x ∈ closedBall (0 : Space d) (r / 2), ∃ V, Patch φ k x V

private lemma normalize_from_charts (aff : H1) {d k : ℕ} {p q : ℝ≥0∞}
    {φ : Space d → ℝ} {r : ℝ} (hcharts : Charts φ r k) :
    (Bound p q (ball 0 (r / 2)) (graph φ) →
      ∃ E, Pert E ∧ Bound p q (ball 0 (1 / 2)) (graph (fun u => Q d k u + E u))) ∧
    ((∀ E, Pert E → Bound p q (ball 0 (1 / 2)) (graph (fun u => Q d k u + E u))) →
      Bound p q (ball 0 (r / 2)) (graph φ)) := by
  constructor
  · intro h
    obtain ⟨V, hV, E, a, b, hE, _, rfl, hab⟩ := hcharts.1
    exact ⟨E, hE, (aff d p q _ _ _ a b isOpen_ball.measurableSet hab).mpr (bound_mono hV h)⟩
  · intro h
    let K := closedBall (0 : Space d) (r / 2)
    have hloc (x : K) : ∃ V, IsOpen V ∧ (x : Space d) ∈ V ∧ Bound p q V (graph φ) := by
      obtain ⟨V, E, a, b, hE, hax, rfl, hab⟩ := hcharts.2 x x.property
      refine ⟨_, a.toHomeomorph.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2), hax⟩, ?_⟩
      exact (aff d p q _ _ _ a b isOpen_ball.measurableSet hab).mp (h E hE)
    choose V hVo hVx hVb using hloc
    have hc : K ⊆ ⋃ x : K, V x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hVx ⟨x, hx⟩⟩
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : Space d) (r / 2)).elim_finite_subcover V hVo hc
    exact bound_finite_cover t V (ball_subset_closedBall.trans ht) hVb

-- A normalized local chart from a Hessian congruence.

abbrev Hess (d : ℕ) := Space d →L[ℝ] Space d →L[ℝ] ℝ

noncomputable def pullH {d : ℕ} (A : Space d →L[ℝ] Space d) (H : Hess d) : Hess d :=
  ((ContinuousLinearMap.compL ℝ (Space d) (Space d) ℝ).flip A).comp (H.comp A)

@[simp] lemma pullH_apply {d : ℕ} (A : Space d →L[ℝ] Space d) (H : Hess d) (u v : Space d) :
    pullH A H u v = H (A u) (A v) := rfl

noncomputable def quadH (d k : ℕ) : Hess d :=
  ∑ i : Fin d, (if (i : ℕ) < k then (1 : ℝ) else -1) •
    (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).smulRight (EuclideanSpace.proj i)

@[simp] lemma quadH_apply {d k : ℕ} (u v : Space d) :
    quadH d k u v = ∑ i : Fin d, (if (i : ℕ) < k then (1 : ℝ) else -1) *
      (WithLp.ofLp u i * WithLp.ofLp v i) := by
  simp only [quadH, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rfl

private lemma quadH_symm {d k : ℕ} (u v : Space d) : quadH d k u v = quadH d k v u := by
  simp only [quadH_apply, mul_comm (WithLp.ofLp u _) (WithLp.ofLp v _)]

private lemma Q_eq {d k : ℕ} (u : Space d) : Q d k u = (1 / 2 : ℝ) • quadH d k u u := by
  simp [Q, pow_two]

private lemma hasFDerivAt_Q {d k : ℕ} (u : Space d) : HasFDerivAt (Q d k) (quadH d k u) u := by
  rw [show Q d k = _ from funext Q_eq]
  have hh := ((quadH d k).hasFDerivAt.clm_apply (hasFDerivAt_id u)).const_smul (1 / 2 : ℝ)
  refine hh.congr_fderiv ?_
  ext v
  simp [quadH_symm (k := k) v u]
  ring

private lemma Q_contDiff (d k : ℕ) : ContDiff ℝ ∞ (Q d k) := by
  rw [show Q d k = _ from funext Q_eq]
  exact ((quadH d k).contDiff.clm_apply contDiff_id).const_smul _

private lemma fderiv_Q (d k : ℕ) : fderiv ℝ (Q d k) = quadH d k :=
  funext fun u => (hasFDerivAt_Q u).fderiv

private lemma Hess_Q {d k : ℕ} (u : Space d) : fderiv ℝ (fderiv ℝ (Q d k)) u = quadH d k := by
  rw [fderiv_Q, ContinuousLinearMap.fderiv]

private noncomputable def centered {d : ℕ} (φ : Space d → ℝ) (x : Space d)
    (A : Space d →L[ℝ] Space d) (s : ℝ) (u : Space d) : ℝ :=
  s • (φ (A u + x) - φ x - fderiv ℝ φ x (A u))

private lemma center_contDiff {d : ℕ} {φ : Space d → ℝ} {x : Space d}
    {A : Space d →L[ℝ] Space d} {s : ℝ} {U : Set (Space d)}
    (hφ : ContDiffOn ℝ ∞ φ U) {V : Set (Space d)}
    (hmap : MapsTo (fun u => A u + x) V U) :
    ContDiffOn ℝ ∞ (centered φ x A s) V := by
  unfold centered
  have hax : ContDiff ℝ ∞ (fun u => A u + x) := A.contDiff.add contDiff_const
  exact (((hφ.comp hax.contDiffOn hmap).sub contDiffOn_const).sub
    ((fderiv ℝ φ x).contDiff.comp A.contDiff).contDiffOn).const_smul s

private lemma center_fderiv {d : ℕ} {φ : Space d → ℝ} {x : Space d}
    {A : Space d →L[ℝ] Space d} {s : ℝ} {u : Space d}
    (hφ : DifferentiableAt ℝ φ (A u + x)) :
    fderiv ℝ (centered φ x A s) u =
      s • ((fderiv ℝ φ (A u + x) - fderiv ℝ φ x).comp A) := by
  have hc := hφ.hasFDerivAt.comp u (A.hasFDerivAt.add_const x)
  have hl := ((fderiv ℝ φ x).comp A).hasFDerivAt (x := u)
  have hd : HasFDerivAt (centered φ x A s) _ u := ((hc.sub_const (φ x)).sub hl).const_smul s
  rw [hd.fderiv]
  ext v
  simp

private lemma center_hess {d : ℕ} {φ : Space d → ℝ} {x : Space d}
    {A : Space d →L[ℝ] Space d} {s : ℝ} {u : Space d}
    (hφ : ContDiffAt ℝ ∞ φ (A u + x)) :
    fderiv ℝ (fderiv ℝ (centered φ x A s)) u =
      s • pullH A (fderiv ℝ (fderiv ℝ φ) (A u + x)) := by
  let P := (ContinuousLinearMap.compL ℝ (Space d) (Space d) ℝ).flip A
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) (A u + x) :=
    (hφ.fderiv_right (m := 1) (by rw [one_add_one_eq_two]; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).differentiableAt one_ne_zero
  have hC := hD.hasFDerivAt.comp u (A.hasFDerivAt.add_const x)
  have hP := P.hasFDerivAt.comp u (hC.sub_const (fderiv ℝ φ x))
  have hev : (fun v => s • P (fderiv ℝ φ (A v + x) - fderiv ℝ φ x)) =ᶠ[𝓝 u]
      fderiv ℝ (centered φ x A s) := by
    have hnear := (hφ.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).eventually (by decide)
    have hnear' := (A.continuous.add continuous_const).continuousAt.eventually hnear
    filter_upwards [hnear'] with v hv
    rw [center_fderiv (hv.differentiableAt one_ne_zero)]
    rfl
  exact ((hP.const_smul s).congr_of_eventuallyEq hev.symm).fderiv

private lemma scale_pull {d : ℕ} (A : Space d →L[ℝ] Space d) (H : Hess d) (s t : ℝ)
    (ht : t ≠ 0) : (s / t^2) • pullH (t • A) H = s • pullH A H := by
  ext u v
  simp only [smul_apply, pullH_apply, map_smul, smul_eq_mul]
  field_simp


private noncomputable def snocEquiv (d : ℕ) : (Space d × ℝ) ≃L[ℝ] Space (d + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.snoc (WithLp.ofLp p.1) p.2)
      invFun := fun u => (WithLp.toLp 2 (Fin.init (WithLp.ofLp u)), WithLp.ofLp u (Fin.last d))
      left_inv := by intro p; simp
      right_inv := by intro p; exact congrArg (WithLp.toLp 2) (Fin.snoc_init_self _)
      map_add' := by
        intro u v
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      map_smul' := by
        intro r u
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }

private noncomputable def scaleEquiv (n : ℕ) (t : ℝ) (ht : t ≠ 0) : Space n ≃L[ℝ] Space n :=
  ContinuousLinearEquiv.equivOfInverse (t • ContinuousLinearMap.id ℝ (Space n))
    (t⁻¹ • ContinuousLinearMap.id ℝ (Space n))
    (fun x => by simp [smul_smul, ht]) (fun x => by simp [smul_smul, ht])

private noncomputable def graphEquiv {d : ℕ} (A : Space d ≃L[ℝ] Space d)
    (s : ℝ) (hs : s ≠ 0) (D : Space d →L[ℝ] ℝ) : Space (d + 1) ≃L[ℝ] Space (d + 1) :=
  (snocEquiv d).symm.trans ((LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => (A u.1, D (A u.1) + s⁻¹ * u.2)
      invFun := fun v => (A.symm v.1, s * (v.2 - D v.1))
      left_inv := by intro u; ext <;> simp [hs]
      right_inv := by intro v; ext <;> simp [hs]
      map_add' := by intro u v; ext <;> simp <;> ring
      map_smul' := by intro t u; ext <;> simp <;> ring }).trans (snocEquiv d))

def Congruence {d : ℕ} (H : Hess d) (k : ℕ) : Prop :=
  ∃ (A : Space d ≃L[ℝ] Space d) (s : ℝ), s ≠ 0 ∧ s • pullH A.toContinuousLinearMap H = quadH d k

set_option maxHeartbeats 1000000 in
private lemma chart_at {d k : ℕ} {φ : Space d → ℝ} {W V : Set (Space d)} {x : Space d}
    (hW : IsOpen W) (hV : IsOpen V) (hxW : x ∈ W) (hxV : x ∈ V)
    (hφ : ContDiffOn ℝ ∞ φ W) (hH : Congruence (fderiv ℝ (fderiv ℝ φ) x) k) :
    ∃ U, U ⊆ V ∧ Patch φ k x U := by
  obtain ⟨B, s, hs, hB⟩ := hH
  let L := B.toContinuousLinearMap
  let J := fderiv ℝ (fderiv ℝ φ)
  have hJ : ContinuousOn J W :=
    ((hφ.fderiv_of_isOpen hW (m := (∞ : ℕ∞ω)) (by simp)).fderiv_of_isOpen hW
      (m := (∞ : ℕ∞ω)) (by simp)).continuousOn
  have hJx := (hJ x hxW).continuousAt (hW.mem_nhds hxW)
  let P := (ContinuousLinearMap.compL ℝ (Space d) (Space d) ℝ).flip L
  have hcont : ContinuousAt (fun y => s • pullH L (J y)) x := by
    change ContinuousAt (fun y => s •
      (ContinuousLinearMap.compL ℝ (Space d) (Space d →L[ℝ] ℝ) (Space d →L[ℝ] ℝ) P)
        ((ContinuousLinearMap.compL ℝ (Space d) (Space d) (Space d →L[ℝ] ℝ)).flip L (J y))) x
    fun_prop
  have hn : ∀ᶠ y in 𝓝 x, y ∈ W ∩ V ∧ ‖s • pullH L (J y) - quadH d k‖ < (1 : ℝ) / 10 := by
    have hm := (hcont.eventually (Metric.ball_mem_nhds (s • pullH L (J x))
      (by norm_num : (0 : ℝ) < 1 / 10)))
    filter_upwards [(hW.inter hV).mem_nhds ⟨hxW, hxV⟩, hm] with y hy hh
    refine ⟨hy, ?_⟩
    change dist (s • pullH L (J y)) (s • pullH L (J x)) < _ at hh
    have ht : ‖s • pullH L (J y) - s • pullH L (J x)‖ < (1 : ℝ) / 10 :=
      (dist_eq_norm (s • pullH L (J y)) (s • pullH L (J x))) ▸ hh
    rw [show s • pullH L (J x) = quadH d k from hB] at ht
    exact ht
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hn
  let t := δ / (4 * (‖L‖ + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  let A := (scaleEquiv d t ht.ne').trans B
  have hA : A.toContinuousLinearMap = t • L := by
    apply DFunLike.ext
    intro u
    change B (t • u) = t • B u
    exact map_smul B t u
  let a := A.toContinuousAffineEquiv.trans (ContinuousAffineEquiv.vaddConst ℝ x)
  let m := s / t^2
  have hm : m ≠ 0 := div_ne_zero hs (pow_ne_zero _ ht.ne')
  let b := (graphEquiv A m hm (fderiv ℝ φ x)).toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.vaddConst ℝ (graph φ x))
  let E := fun u => centered φ x A.toContinuousLinearMap m u - Q d k u
  have ha (u : Space d) : a u = A u + x := rfl
  have hsmall (u : Space d) (hu : u ∈ ball (0 : Space d) 2) : a u ∈ ball x δ := by
    have hu' : ‖u‖ < 2 := by simpa [mem_ball, dist_eq_norm] using hu
    rw [mem_ball, ha, dist_eq_norm, add_sub_cancel_right]
    change ‖A.toContinuousLinearMap u‖ < δ
    rw [hA, smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hle : t * ‖L u‖ ≤ t * (‖L‖ * 2) := by
      apply mul_le_mul_of_nonneg_left _ ht.le
      refine (L.le_opNorm u).trans ?_
      gcongr
    refine hle.trans_lt ?_
    dsimp [t]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hδ.le (norm_nonneg L)]
  have hmap : MapsTo (fun u => A u + x) (ball 0 2) W :=
    fun u hu => (hδsub (hsmall u hu)).1.1
  have hF := center_contDiff (A := A.toContinuousLinearMap) (s := m) hφ hmap
  have hE_cd : ContDiffOn ℝ ∞ E (ball 0 2) := hF.sub (Q_contDiff d k).contDiffOn
  have h0 : (0 : Space d) ∈ ball 0 2 := mem_ball_self (by norm_num)
  have ha0 : a 0 = x := by simp [ha]
  have hDh (u : Space d) (hu : u ∈ ball (0 : Space d) 2) :
      fderiv ℝ (fderiv ℝ E) u = s • pullH L (J (a u)) - quadH d k := by
    have hx : ContDiffAt ℝ ∞ φ (A u + x) := hφ.contDiffAt (hW.mem_nhds (hmap hu))
    have hnbr : ∀ᶠ v in 𝓝 u, v ∈ ball (0 : Space d) 2 := isOpen_ball.mem_nhds hu
    have hdeq : fderiv ℝ E =ᶠ[𝓝 u]
        fun z => fderiv ℝ (centered φ x A.toContinuousLinearMap m) z - fderiv ℝ (Q d k) z := by
      filter_upwards [hnbr] with v hv
      exact fderiv_sub ((hF.contDiffAt (isOpen_ball.mem_nhds hv)).differentiableAt (by simp))
        ((Q_contDiff d k).differentiable (by simp) v)
    have hDf : DifferentiableAt ℝ (fderiv ℝ (centered φ x A.toContinuousLinearMap m)) u :=
      ((hF.fderiv_of_isOpen isOpen_ball (m := 1) (by
        rw [one_add_one_eq_two]
        exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt
        (isOpen_ball.mem_nhds hu)).differentiableAt one_ne_zero
    have hDq : DifferentiableAt ℝ (fderiv ℝ (Q d k)) u := by
      rw [fderiv_Q]
      exact (quadH d k).differentiableAt
    have hcenter := center_hess (A := A.toContinuousLinearMap) (s := m) hx
    have hquad := Hess_Q (k := k) u
    rw [hdeq.fderiv_eq, fderiv_fun_sub hDf hDq, hcenter, hquad]
    change (s / t^2) • pullH A.toContinuousLinearMap (J (a u)) - quadH d k = _
    rw [hA, scale_pull L _ s t ht.ne']
  have hE : Pert E := by
    refine ⟨hE_cd, by simp [E, centered, Q_eq], ?_, ?_, ?_⟩
    · change fderiv ℝ (fun u => centered φ x A.toContinuousLinearMap m u - Q d k u) 0 = 0
      rw [fderiv_fun_sub ((hF.contDiffAt (isOpen_ball.mem_nhds h0)).differentiableAt (by simp))
        ((Q_contDiff d k).differentiable (by simp) 0), fderiv_Q,
        center_fderiv (by simpa using ((hφ.contDiffAt (hW.mem_nhds hxW)).differentiableAt
          (by simp : (∞ : ℕ∞ω) ≠ 0)))]
      simp
    · rw [hDh 0 h0, ha0, show s • pullH L (J x) = quadH d k from hB]
      exact sub_self _
    · intro u hu
      rw [hDh u hu]
      exact (hδsub (hsmall u hu)).2.le
  refine ⟨a '' ball 0 (1 / 2), ?_, E, a, b, hE, ha0, rfl, fun u _ => ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hδsub (hsmall u (ball_subset_ball (by norm_num) hu))).1.2
  · have hb : b (graph (fun y => Q d k y + E y) u) =
        (snocEquiv d) (A u, fderiv ℝ φ x (A u) + m⁻¹ * (Q d k u + E u)) + graph φ x := by
      let p : Space d × ℝ := (u, Q d k u + E u)
      change (graphEquiv A m hm (fderiv ℝ φ x)) (snocEquiv d p) + graph φ x = _
      congr 1
      change snocEquiv d
        (A ((snocEquiv d).symm (snocEquiv d p)).1,
          fderiv ℝ φ x (A ((snocEquiv d).symm (snocEquiv d p)).1) +
            m⁻¹ * ((snocEquiv d).symm (snocEquiv d p)).2) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
    rw [hb, ha]
    have hv : fderiv ℝ φ x (A u) + m⁻¹ * (Q d k u + E u) = φ (A u + x) - φ x := by
      change fderiv ℝ φ x (A u) + m⁻¹ * (Q d k u +
        (m * (φ (A u + x) - φ x - fderiv ℝ φ x (A u)) - Q d k u)) = _
      field_simp
      ring
    rw [hv]
    change snocEquiv d (A u + x, φ (A u + x)) =
      snocEquiv d (A u, φ (A u + x) - φ x) + snocEquiv d (x, φ x)
    rw [← map_add]
    exact congrArg (snocEquiv d) (Prod.ext rfl (sub_add_cancel _ _).symm)

-- Inertia of the Hessian on the connected parameter ball.

private noncomputable def qform {d : ℕ} (H : Hess d) : QuadraticForm ℝ (Space d) :=
  LinearMap.BilinMap.toQuadraticMap H.toLinearMap₁₂

private lemma qform_apply {d : ℕ} (H : Hess d) (v : Space d) : qform H v = H v v := rfl

private lemma qform_assoc {d : ℕ} {H : Hess d} (hs : ∀ u v, H u v = H v u) :
    QuadraticMap.associated (qform H) = H.toLinearMap₁₂ :=
  QuadraticMap.associated_left_inverse ℝ hs

private lemma inertia_total {d : ℕ} {H : Hess d} (hs : ∀ u v, H u v = H v u)
    (hi : ∀ v, H v = 0 → v = 0) :
    (sigPos (qform H)) + (sigNeg (qform H)) = d := by
  have hker : (qform H).radical = ⊥ := by
    rw [QuadraticMap.radical_eq_ker_associated, qform_assoc hs, LinearMap.ker_eq_bot']
    intro v hv
    apply hi
    ext w
    exact DFunLike.congr_fun hv w
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := qform H)
  rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h
  exact h

private lemma pos_stable {d : ℕ} (H : Hess d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ J : Hess d, ‖J - H‖ < δ → (sigPos (qform H)) ≤ (sigPos (qform J)) := by
  obtain ⟨V, hVrank, hVpos⟩ := exists_finrank_eq_sigPos_and_posDef (qform H)
  let S := sphere (0 : V) 1
  by_cases hS : S.Nonempty
  · have hcont : Continuous (fun v : V => H (v : Space d) (v : Space d)) :=
      H.continuous₂.comp (continuous_subtype_val.prodMk continuous_subtype_val)
    obtain ⟨z, hz, hzmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hS hcont.continuousOn
    have hz1 : ‖z‖ = 1 := by simpa [mem_sphere, dist_eq_norm] using hz
    have hpos : 0 < H z z := hVpos z (by intro h; simp [h] at hz1)
    refine ⟨H z z, hpos, fun J hJ => ?_⟩
    rw [← hVrank]
    apply le_sigPos_of_posDef (qform J) (V := V)
    intro v hv
    let u := ‖v‖⁻¹ • v
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu1 : ‖u‖ = 1 := by
      change ‖‖v‖⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvn, inv_mul_cancel₀ hvn.ne']
    have huS : u ∈ S := by simpa [S, mem_sphere, dist_eq_norm] using hu1
    have habs := (J - H).le_opNorm₂ (u : Space d) (u : Space d)
    change ‖(J - H) (u : Space d) (u : Space d)‖ ≤ ‖J - H‖ * ‖u‖ * ‖u‖ at habs
    rw [hu1, mul_one, mul_one] at habs
    have hu_pos : 0 < J u u := by
      have hm : H z z ≤ H u u := hzmin huS
      simp only [sub_apply, Real.norm_eq_abs] at habs
      have hless := (abs_le.mp habs).1
      linarith
    have hscale : (‖v‖ : ℝ) • u = v := by
      change ‖v‖ • (‖v‖⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    change 0 < J v v
    rw [← hscale]
    simp only [Submodule.coe_smul, map_smul, smul_apply, smul_eq_mul]
    positivity
  · refine ⟨1, zero_lt_one, fun J _ => ?_⟩
    have hzero (v : V) : v = 0 := by
      by_contra hv
      have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      apply hS
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      have hz : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
      simpa [S, mem_sphere, dist_zero_right] using hz
    let _ : Subsingleton V := ⟨fun u v => (hzero u).trans (hzero v).symm⟩
    rw [← hVrank, Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _

private lemma inertia_locally_constant {d : ℕ} {S : Set (Space d)} {J : Space d → Hess d}
    (hJ : ContinuousOn J S) (hs : ∀ x ∈ S, ∀ u v, J x u v = J x v u)
    (hi : ∀ x ∈ S, ∀ v, J x v = 0 → v = 0) :
    IsLocallyConstant (fun x : S => ((sigPos (qform (J x))), (sigNeg (qform (J x))))) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let H := J x
  have hC : Continuous (fun x : S => J x) := continuousOn_iff_continuous_domRestrict.mp hJ
  obtain ⟨δ, hδ, hp⟩ := pos_stable H
  obtain ⟨ε, hε, hn⟩ := pos_stable (-H)
  have hclose := hC.continuousAt.eventually (Metric.ball_mem_nhds H (lt_min hδ hε))
  filter_upwards [hclose] with y hy
  have hy' : ‖J y - H‖ < min δ ε := (dist_eq_norm (J y) H) ▸ hy
  have hpos := hp (J y) (hy'.trans_le (min_le_left _ _))
  have hneg := hn (-J y) (by
    rw [show -J y - -H = -(J y - H) by abel, norm_neg (J y - H)]
    exact hy'.trans_le (min_le_right _ _))
  have hneg' : (sigNeg (qform H)) ≤ (sigNeg (qform (J y))) := by
    have hf (A : Hess d) : qform (-A) = -qform A := by ext v; rfl
    rw [hf, hf] at hneg
    simpa only [sigPos_neg] using hneg
  have hxsum := inertia_total (hs x x.property) (hi x x.property)
  have hysum := inertia_total (hs y y.property) (hi y y.property)
  change (sigPos (qform H)) + (sigNeg (qform H)) = d at hxsum
  change (sigPos (qform H)) ≤ (sigPos (qform (J y))) at hpos
  change ((sigPos (qform (J y))), (sigNeg (qform (J y)))) = ((sigPos (qform H)), (sigNeg (qform H)))
  exact Prod.ext (by omega) (by omega)

private lemma canonical_positive {d : ℕ} {H : Hess d}
    (hs : ∀ u v, H u v = H v u) (hi : ∀ v, H v = 0 → v = 0) :
    ∃ A : Space d ≃L[ℝ] Space d,
      pullH A.toContinuousLinearMap H = quadH d (sigPos (qform H)) := by
  classical
  let k := (sigPos (qform H))
  have hfin : Module.finrank ℝ (Space d) = d := by simp
  have hsep : (QuadraticMap.associated (qform H)).SeparatingLeft := by
    rw [qform_assoc hs]
    intro u hu
    apply hi
    ext v
    exact hu v
  let Diag := fun n : ℕ => ∃ w : Fin n → ℝ,
    (∀ i, w i = -1 ∨ w i = 1) ∧
      QuadraticMap.Equivalent (qform H) (QuadraticMap.weightedSumSquares ℝ w)
  have hdiag' : Diag (Module.finrank ℝ (Space d)) :=
    QuadraticForm.equivalent_one_neg_one_weighted_sum_squared (qform H) hsep
  obtain ⟨w, hw, ⟨e⟩⟩ := hfin ▸ hdiag' 
  have hk : k ≤ d := (sigPos_le_finrank (qform H)).trans (by simp)
  have hCard : Fintype.card {i : Fin d // 0 < w i} = k :=
    (Set.fintypeCard_eq_ncard {i | 0 < w i}).trans
      ((QuadraticForm.sigPos_of_equiv_weightedSumSquares (Q := qform H)) ⟨e⟩).symm
  let I := {i : Fin d // (i : ℕ) < k}
  let eI : I ≃ Fin k :=
    { toFun := fun i => ⟨i.1, i.2⟩
      invFun := fun j => ⟨Fin.castLE hk j, j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let f : I ≃ {i : Fin d // 0 < w i} := eI.trans (Fintype.equivFinOfCardEq hCard).symm
  let π := f.extendSubtype
  have hπ (i : Fin d) : w (π i) = if (i : ℕ) < k then (1 : ℝ) else -1 := by
    by_cases h : (i : ℕ) < k
    · have hp : 0 < w (π i) := f.extendSubtype_mem i h
      rw [if_pos h]
      rcases hw (π i) with h' | h'
      · linarith
      · exact h'
    · have hp : ¬0 < w (π i) := f.extendSubtype_not_mem i h
      rw [if_neg h]
      rcases hw (π i) with h' | h'
      · exact h'
      · exact (hp (by linarith)).elim
  let R := LinearEquiv.funCongrLeft ℝ ℝ π.symm
  let A := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toLinearEquiv.trans
    (R.trans e.symm.toLinearEquiv)).toContinuousLinearEquiv
  refine ⟨A, ?_⟩
  have hdiag (u : Space d) : H (A u) (A u) = quadH d k u u := by
    have he := e.symm.map_app (R (WithLp.ofLp u))
    change H (A u) (A u) = QuadraticMap.weightedSumSquares ℝ w (R (WithLp.ofLp u)) at he
    rw [he, QuadraticMap.weightedSumSquares_apply, quadH_apply]
    refine (Equiv.sum_comp π _).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    change w (π i) * (WithLp.ofLp u (π.symm (π i)) * WithLp.ofLp u (π.symm (π i))) = _
    rw [hπ, Equiv.symm_apply_apply]
  ext u v
  have hp := hdiag (u + v)
  rw [map_add A] at hp
  simp only [map_add, add_apply, hs (A v) (A u), quadH_symm (k := k) v u] at hp
  have hu := hdiag u
  have hv := hdiag v
  rw [pullH_apply]
  change H (A u) (A v) = quadH d k u v
  linarith

private lemma hess_injective {d : ℕ} {F : Space d → Space d →L[ℝ] ℝ}
    {W : Set (Space d)} {x v : Space d} {c : ℝ}
    (hc : 0 < c) (hW : IsOpen W) (hx : x ∈ W) (hF : DifferentiableAt ℝ F x)
    (hl : ∀ y ∈ W, c * ‖y - x‖ ≤ ‖F y - F x‖)
    (hv : fderiv ℝ F x v = 0) : v = 0 := by
  let G := fun t : ℝ => F (t • v + x)
  have hlin : HasDerivAt (fun t : ℝ => t • v + x) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).add_const x
  have hG : HasDerivAt G (fderiv ℝ F x v) 0 := by
    have hf : HasFDerivAt F (fderiv ℝ F x) ((0 : ℝ) • v + x) := by
      simpa using hF.hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) hlin
  have hlim := hG.tendsto_slope_zero.norm
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, t • v + x ∈ W :=
    hlin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      (by simpa using hW.mem_nhds hx)
  have hevent : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      c * ‖v‖ ≤ ‖t⁻¹ • (G t - G 0)‖ := by
    filter_upwards [hnear, self_mem_nhdsWithin] with t ht ht0
    have htn : t ≠ 0 := ht0
    have hh := hl _ ht
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, ← mul_left_comm] at hh
    rw [norm_smul, Real.norm_eq_abs, abs_inv, le_inv_mul_iff₀ (abs_pos.mpr htn)]
    simpa [G] using hh
  have hz := ge_of_tendsto hlim (by simpa only [zero_add] using hevent)
  rw [hv, norm_zero] at hz
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hz hc) (norm_nonneg _))

private lemma charts_of_gradient {d : ℕ} {φ : Space d → ℝ} {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hφ : ContDiffOn ℝ ∞ φ (ball 0 (2 * r)))
    (hl : ∀ u ∈ ball (0 : Space d) (2 * r), ∀ v ∈ ball (0 : Space d) (2 * r),
      c * ‖u - v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ v‖) :
    ∃ k, d ≤ 2 * k ∧ k ≤ d ∧ Charts φ r k := by
  let W := ball (0 : Space d) (2 * r)
  let J := fderiv ℝ (fderiv ℝ φ)
  have hW : IsOpen W := isOpen_ball
  have hD := (contDiffOn_infty_iff_fderiv_of_isOpen hW).mp hφ |>.2
  have hJ : ContinuousOn J W :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hW).mp hD).2.continuousOn
  have hx0 : (0 : Space d) ∈ W := mem_ball_self (by positivity)
  have hsym (x : Space d) (hx : x ∈ W) : ∀ u v, J x u v = J x v u :=
    (hφ.contDiffAt (hW.mem_nhds hx)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hinj (x : Space d) (hx : x ∈ W) : ∀ v, J x v = 0 → v = 0 := by
    intro v hv
    exact hess_injective hc hW hx ((hD.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
      (fun y hy => hl y hy x hx) hv
  have hloc := inertia_locally_constant hJ hsym hinj
  let _ : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : Space d) (2 * r)).isPreconnected
  have hall (x : Space d) (hx : x ∈ W) :
      ((sigPos (qform (J x))), (sigNeg (qform (J x)))) =
        ((sigPos (qform (J 0))), (sigNeg (qform (J 0)))) :=
    hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨0, hx0⟩
  let kPos := (sigPos (qform (J 0)))
  let kNeg := (sigNeg (qform (J 0)))
  have hsum : kPos + kNeg = d := inertia_total (hsym 0 hx0) (hinj 0 hx0)
  have hcong : ∃ k, d ≤ 2 * k ∧ k ≤ d ∧ ∀ x ∈ W, Congruence (J x) k := by
    by_cases hh : kNeg ≤ kPos
    · refine ⟨kPos, by omega, by omega, fun x hx => ?_⟩
      obtain ⟨A, hA⟩ := canonical_positive (hsym x hx) (hinj x hx)
      have h : sigPos (qform (J x)) = kPos := congrArg Prod.fst (hall x hx)
      exact ⟨A, 1, one_ne_zero, by simpa only [one_smul, h] using hA⟩
    · refine ⟨kNeg, by omega, by omega, fun x hx => ?_⟩
      obtain ⟨A, hA⟩ := canonical_positive (H := -J x) (fun u v => by simp [hsym x hx u v])
        (fun v hv => hinj x hx v (by simpa using hv))
      have hneg : qform (-J x) = -(qform (J x)) := by ext v; rfl
      have h : sigNeg (qform (J x)) = kNeg := congrArg Prod.snd (hall x hx)
      have hcon : pullH A.toContinuousLinearMap (-J x) = (-1 : ℝ) • pullH A.toContinuousLinearMap (J x) := by
        ext u v
        simp
      rw [hcon, hneg, sigPos_neg, h] at hA
      exact ⟨A, -1, neg_ne_zero.mpr one_ne_zero, hA⟩
  obtain ⟨k, hk, hkd, hcon⟩ := hcong
  refine ⟨k, hk, hkd, ?_, fun x hx => ?_⟩
  · exact chart_at hW isOpen_ball hx0 (mem_ball_self (by positivity)) hφ (hcon 0 hx0)
  · have hxW : x ∈ W := (closedBall_subset_ball (by linarith : r / 2 < 2 * r)) hx
    obtain ⟨V, _, hV⟩ := chart_at hW hW hxW hxW hφ (hcon x hxW)
    exact ⟨V, hV⟩

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H1

open OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H1 in

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro d hd p q hp hpt hq hqt φ r c hr hc hφ hφ0 hDφ0 hl
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos ((zero_lt_one.trans_le hq).ne') hqt.ne
  obtain ⟨k, hk, hkd, charts⟩ := charts_of_gradient hr hc hφ hl
  obtain ⟨hdn, hup⟩ := normalize_from_charts bound_affine (p := p) (q := q) charts
  refine ⟨k, hk, hkd, ?_, ?_⟩
  · intro h
    obtain ⟨E, hE, hR⟩ := hdn ((bound_iff hqpos).mpr h)
    exact ⟨E, hE, (bound_iff hqpos).mp hR⟩
  · intro h
    exact (bound_iff hqpos).mp (hup fun E hE => (bound_iff hqpos).mpr (h E hE))
