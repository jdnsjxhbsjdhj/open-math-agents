import OMAStatements.S_mo_384617
import Mathlib

namespace OMA_Helpers
open MeasureTheory Filter Topology Manifold Bundle
open scoped ContDiff Pointwise RealInnerProductSpace
open OMA.S_mo_384617

abbrev D := Euc 1
abbrev F := Fib 1
abbrev V := Trivial D F

noncomputable section
abbrev μ : Measure D := Measure.hausdorffMeasure (↑(1 : ℕ))
instance haar : μ.IsAddHaarMeasure := by
  simpa [D, Euc, μ] using isAddHaarMeasure_hausdorffMeasure (E := D)

abbrev Z := ℝ × D
abbrev ν : Measure Z := volume.prod μ
abbrev U : Set Z := Set.Ioi 0 ×ˢ Set.univ
lemma op : IsOpen U := isOpen_Ioi.prod isOpen_univ

lemma df {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : D → E}
    (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f := hf.differentiable (by simp)

lemma sec {s : D → F} : IsSmoothSec 1 1 D V s ↔ ContDiff ℝ ∞ s := by
  simp only [IsSmoothSec, ContMDiff, contMDiffAt_section, contMDiffAt_iff_contDiffAt]
  rw [contDiff_iff_contDiffAt]
  rfl

lemma vf {s : D → D} : IsSmoothVF 1 D s ↔ ContDiff ℝ ∞ s :=
  contMDiff_vectorSpace_iff_contDiff (V := s)

lemma time (s : ℝ → D → F) (hs : IsSmoothTimeSec 1 1 D V s) :
    ContDiffOn ℝ ∞ (Function.uncurry s) U := fun z hz =>
  ((contMDiffWithinAt_totalSpace.mp (hs z hz)).2.comp z
    (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffAt.contMDiffWithinAt
    (Set.mapsTo_id _)).contDiffWithinAt

lemma dt (s : ℝ → D → F) (t : ℝ) (p : D) : dtSec (V := V) 1 s t p = deriv (fun a => s a p) t := by
  simp [dtSec, V]

def lc (p v : D) (s : D → D) := fderiv ℝ s p v

lemma lc_ok : IsLeviCivita 1 D lc := by
  simp only [IsLeviCivita, mfderiv_eq_fderiv]
  exact ⟨fun _ _ _ _ => map_add _ _ _, fun _ _ _ _ => map_smul _ _ _,
    fun p (v : D) Y Z hY hZ => DFunLike.congr_fun (fderiv_fun_add (df (vf.mp hY) p)
      (df (vf.mp hZ) p)) v,
    fun p (v : D) f Y hf hY => (DFunLike.congr_fun (fderiv_fun_smul (df hf.contDiff p)
      (df (vf.mp hY) p)) v).trans (add_comm _ _),
    fun X Y hX hY => vf.mpr (((vf.mp hY).fderiv_right (m := ∞) (by simp)).clm_apply (vf.mp hX)),
    fun p (v : D) Y Z hY hZ => (DFunLike.congr_fun (((df (vf.mp hY) p).hasFDerivAt.inner ℝ
      (df (vf.mp hZ) p).hasFDerivAt).fderiv) v).trans (add_comm _ _),
    fun X Y hX hY f hf p => VectorField.fderiv_apply_lieBracket (E := D) (V := X) (W := Y)
      hf.contDiff.contDiffAt (by simp; exact WithTop.coe_le_coe.mpr le_top)
      (df (vf.mp hY) p) (df (vf.mp hX) p)⟩

def h (_ : D) : F →ₗ[ℂ] F →ₗ⋆[ℂ] ℂ := (innerₛₗ ℂ).flip

lemma herm : IsSmoothHermitian 1 1 D V h :=
  ⟨fun _ (u v : F) => inner_conj_symm (𝕜 := ℂ) u v,
    fun _ (u : F) => inner_self_nonneg (𝕜 := ℂ) (x := u),
    fun _ (u : F) hu => (re_inner_self_nonpos (𝕜 := ℂ) (x := u)).mp hu.le,
    fun _ _ hs ht => ((sec.mp ht).inner ℂ (sec.mp hs)).contMDiff⟩

def e : D := EuclideanSpace.single 0 1
def d (f : D → F) (p : D) : F := fderiv ℝ f p e
def L (f : D → F) := d (d f)

lemma ds {f : D → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (d f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dc {f : D → F} (hf : HasCompactSupport f) : HasCompactSupport (d f) :=
  hf.fderiv_apply ℝ e

lemma ibp (f g : D → F) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport f) :
    ∫ p, inner ℂ (f p) (d g p) ∂μ = - ∫ p, inner ℂ (d f p) (g p) ∂μ := by
  have aux {a b : D → F} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport a) :
      Integrable (fun p => inner ℂ (a p) (b p)) μ :=
    (ha.inner ℂ hb).continuous.integrable_of_hasCompactSupport
      (hs.mono fun x hx h0 => hx (by simp [h0]))
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (f := f) (g := g)
    (B := (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := F)).toContinuousLinearMap) (v := e)
    (aux (ds hf) hg (dc hc)) (aux hf (ds hg) hc) (aux hf hg hc)
    (fun p _ => df hf p) (fun p _ => df hg p)

lemma frame (a : D → D) (p : D) (ha : ContDiff ℝ ∞ a) (hu : ⟪a p, a p⟫ = 1)
    (s : D → F) (hs : ContDiff ℝ ∞ s) :
    L s p = fderiv ℝ (fun q => fderiv ℝ s q (a q)) p (a p) -
      fderiv ℝ s p (fderiv ℝ a p (a p)) := by
  have hv : a p = a p 0 • e := by
    ext i
    fin_cases i
    simp [e]
  have ht : a p 0 * a p 0 = 1 := by
    rw [hv, real_inner_smul_left, real_inner_smul_right] at hu
    simpa [e] using hu
  have hd := df (hs.fderiv_right (m := ∞) (by simp)) p
  unfold L d
  rw [fderiv_clm_apply hd (df ha p), fderiv_clm_apply hd (differentiableAt_const e)]
  simp
  rw [hv]
  simp [smul_smul, ht]

lemma lap : IsGeneralizedLaplacian 1 1 D lc V h L L :=
  ⟨fun p v s => fderiv ℝ (show D → F from s) p v, fun _ => 0,
    fun _ _ _ _ => map_add _ _ _,
    fun p a (v : D) s => (map_smul (fderiv ℝ (show D → F from s) p) a v).trans
      (Complex.coe_smul a _).symm,
    fun p (v : D) s t hs ht => DFunLike.congr_fun (fderiv_fun_add (df (sec.mp hs) p)
      (df (sec.mp ht) p)) v,
    fun p (v : D) f s hf hs => by
      simp only [mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun (fderiv_fun_smul (df hf.contDiff p)
        (df (sec.mp hs) p)) v).trans (add_comm _ _),
    fun X s hX hs => sec.mpr (((sec.mp hs).fderiv_right (m := ∞) (by simp)).clm_apply (vf.mp hX)),
    fun _ _ => sec.mpr contDiff_zero_fun,
    fun p U E _ hp hE hU s hs => by
      simp only [Fin.sum_univ_one, LinearMap.zero_apply, add_zero]
      exact frame (E 0) p (vf.mp (hE 0)) ((hU p hp 0 0).trans (if_pos rfl)) s (sec.mp hs),
    fun s hs => sec.mpr (ds (ds (sec.mp hs))),
    fun s t hs ht _ ct => (ibp t (d s) (sec.mp ht) (ds (sec.mp hs)) ct).trans
      (neg_eq_iff_eq_neg.mpr (ibp (d t) s (ds (sec.mp ht)) (sec.mp hs) (dc ct)))⟩

variable {c : Z → ℂ}

def Wild (c : Z → ℂ) : Prop :=
  (∀ z, c z = 1 ∨ c z = -1) ∧ ∀ a s, MeasurableSet s → (∀ x ∈ s, c x = a) → ν s = 0

lemma vanish (hc : Wild c) (g : Z → ℂ) (hg : AEMeasurable g ν)
    (he : ∀ z, g z ≠ 0 → g z = c z) : ∀ᵐ z ∂ν, g z = 0 := by
  have aux (a : ℂ) (ha : a ≠ 0) : ∀ᵐ z ∂ν, g z ≠ a := by
    obtain ⟨t, hsub, ht, hte⟩ :=
      (nullMeasurableSet_eq_fun hg (aemeasurable_const (b := a))).exists_measurable_subset_ae_eq
    have := hc.2 a t ht fun z hz => by
      have h : g z = a := hsub hz
      exact (he z (h.symm ▸ ha)).symm.trans h
    exact ae_iff.mpr (by simpa using (measure_congr hte.symm).trans this)
  filter_upwards [aux 1 one_ne_zero, aux (-1) (by simp)] with z h1 h2
  by_contra hn
  rw [he z hn] at h1 h2
  exact (hc.1 z).elim h1 h2

lemma zero_int (hc : Wild c) (ψ : Z → ℂ) (hp : Continuous ψ) :
    ∫ z, c z * ψ z ∂ν = 0 := by
  by_cases hi : Integrable (fun z => c z * ψ z) ν
  · exact integral_eq_zero_of_ae ((vanish hc _ (hi.aemeasurable.div hp.measurable.aemeasurable)
      fun z _ => by by_cases ψ z = 0 <;> simp_all).mono fun z _ => by
        by_cases ψ z = 0 <;> simp_all)
  · exact integral_undef hi

lemma signs : ∃ c : Z → ℂ, Wild c := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  let w := √2 - f √2
  have hw : w ≠ 0 := sub_ne_zero.mpr (irrational_sqrt_two.ne_rat _)
  have hw' : f w = 0 := by simp [w, ← Rat.smul_one_eq_cast, hf]
  refine ⟨fun z => if Even ⌊f z.1⌋ then 1 else -1, fun z => ite_eq_or_eq _ _ _,
    fun a s hs hc => ?_⟩
  by_contra hn
  let g : ℝ → Z := fun x => (x * w - 1, 0)
  have h0 : g w⁻¹ = 0 := by simp [g, hw]
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.mem_nhds ((show Continuous g by unfold g; fun_prop
    ).continuousAt.preimage_mem_nhds (by
      rw [h0]; exact Measure.sub_mem_nhds_zero_of_addHaar_pos ν s hs (pos_of_ne_zero hn)))
  obtain ⟨x, hx, y, hy, he⟩ := Set.mem_sub.mp (show g q ∈ s - s from hq)
  have := congrArg (f ∘ Prod.fst) he
  simp [g, ← Rat.smul_def, hw', hf] at this
  have := (hc x hx).trans (hc y hy).symm
  simp only [show f x.1 = f y.1 - 1 by linarith, Int.floor_sub_one, Int.even_sub_one] at this
  split_ifs at this <;> norm_num at *

lemma spatial (s : ℝ → D → F) (hs : ContDiff ℝ ∞ (Function.uncurry s)) :
    ContDiff ℝ ∞ (fun z : Z => d (s z.1) z.2) := by
  have hh : ContDiff ℝ ∞ (Function.uncurry (fun z : Z => s z.1)) :=
    hs.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  exact hh.fderiv_apply contDiff_snd contDiff_const (by simp)

def u (c : Z → ℂ) (b : F) (t : ℝ) (p : D) : F := c (t,p) • b

end
end OMA_Helpers

section
open OMA_Helpers OMA.S_mo_384617 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384617.main) := by
  intro main
  obtain ⟨c, hc⟩ := signs
  let b : F := EuclideanSpace.single 0 1
  have hb : ‖b‖ = 1 := by simp [b]
  obtain ⟨s, hs, he⟩ := main 1 D 1 V h lc L L (u c b) le_rfl le_rfl herm lc_ok lap
    (fun a t K _ _ hk => by
      have eq (z : Z) : hnorm (V := V) h z.2 (u c b z.1 z.2) = 1 := by
        rcases hc.1 z with h' | h' <;> simp [hnorm, h, u, h', hb]
      simp_rw [eq]
      exact continuousOn_const.integrableOn_compact (isCompact_Icc.prod hk))
    (fun s hs _ ht => by
      have ha : ContDiff ℝ _ (Function.uncurry s) := (contMDiff_of_tsupport fun x hx =>
        ((time s hs).contDiffAt (op.mem_nhds (ht hx))).contMDiffAt).contDiff
      have hh : ContDiff ℝ _ (Function.uncurry fun (z : Z) (a : ℝ) => s a z.2) :=
        ha.comp (contDiff_snd.prodMk contDiff_fst.snd)
      simp_rw [dt]
      simp only [h, u, LinearMap.flip_apply, innerₛₗ_apply_apply, inner_smul_right]
      exact zero_int hc _ (((hh.fderiv_apply contDiff_fst (contDiff_const (c := (1 : ℝ)))
        (by simp)).neg.sub (spatial (fun t => d (s t)) (spatial s ha))).continuous.inner continuous_const))
  have hm : AEMeasurable (U.indicator c) ν := by
    rw [aemeasurable_indicator_iff op.measurableSet]
    refine (((continuousOn_const (c := b)).inner (𝕜 := ℂ)
      (time s hs).continuousOn).aemeasurable op.measurableSet).congr ?_
    unfold ν U
    rw [← Measure.prod_restrict, Measure.restrict_univ]
    filter_upwards [he] with z hz
    simp [Function.uncurry, hz, u, inner_smul_right, inner_self_eq_norm_sq_to_K, hb]
  exact (op.measure_pos ν ⟨(1, 0), by simp [U]⟩).ne' (measure_mono_null
    (fun z h => (Set.indicator_of_mem h c).trans_ne (by rcases hc.1 z with h' | h' <;> simp [h']))
    (ae_iff.mp (vanish hc _ hm fun z hn => Set.eqOn_indicator (Set.mem_of_indicator_ne_zero hn))))

end
