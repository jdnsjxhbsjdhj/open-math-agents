import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_283568 Filter Topology
open scoped ContDiff

private lemma derivative_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E3 → F} {x : E3} {c k : ℝ} (hc : c ≠ 0)
    (hx : DifferentiableAt ℝ g x) (hcx : DifferentiableAt ℝ g (c • x))
    (he : (fun y => g (c • y)) =ᶠ[nhds x] fun y => k • g y) :
    fderiv ℝ g (c • x) = (c⁻¹ * k) • fderiv ℝ g x := by
  have hscalar : HasFDerivAt (fun y : E3 => c • y)
      (c • ContinuousLinearMap.id ℝ E3) x := by
    exact (hasFDerivAt_id (𝕜 := ℝ) x).const_smul c
  have h₁ := hcx.hasFDerivAt.comp x hscalar
  have h₂ := hx.hasFDerivAt.const_smul k
  have heq := (h₁.congr_of_eventuallyEq he.symm).unique h₂
  have heq' : c • fderiv ℝ g (c • x) = k • fderiv ℝ g x := by
    simpa [ContinuousLinearMap.comp_smul] using heq
  calc
    fderiv ℝ g (c • x) = c⁻¹ • (c • fderiv ℝ g (c • x)) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = (c⁻¹ * k) • fderiv ℝ g x := by rw [heq', smul_smul]

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro g M hg hhom hb y hy _
  have hypos : 0 < ‖y‖ := by linarith
  have hy0 : y ≠ 0 := norm_pos_iff.mp hypos
  let r := ‖y‖
  let x : S2 := ⟨r⁻¹ • y, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hypos.ne'⟩
  have hxy : r • (x : E3) = y := by
    change r • (r⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
  have hx0 : (x : E3) ≠ 0 := smul_ne_zero (inv_ne_zero hypos.ne') hy0
  have hopen : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hd : ∀ z : E3, z ≠ 0 → DifferentiableAt ℝ g z := by
    intro z hz
    exact (hg.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by norm_num)
  have hd' : ∀ z : E3, z ≠ 0 → DifferentiableAt ℝ (fderiv ℝ g) z := by
    intro z hz
    exact ((hg.fderiv_of_isOpen (m := 1) hopen (by norm_num)).contDiffAt
      (hopen.mem_nhds hz)).differentiableAt (by norm_num)
  have hscale : ∀ z : E3, z ≠ 0 →
      fderiv ℝ g (r • z) = r⁻¹ • fderiv ℝ g z := by
    intro z hz
    simpa using derivative_scale (k := 1) hypos.ne' (hd z hz)
      (hd (r • z) (smul_ne_zero hypos.ne' hz))
      (Filter.Eventually.of_forall fun w => by
        change g (r • w) = (1 : ℝ) • g w
        rw [one_smul]
        exact hhom r hypos w)
  have hscale₂ := derivative_scale hypos.ne' (hd' x hx0)
    (hd' (r • (x : E3)) (smul_ne_zero hypos.ne' hx0))
    (Filter.eventually_of_mem (hopen.mem_nhds hx0) fun z hz => hscale z hz)
  have hval := hhom r hypos x
  have hgrad := hscale x hx0
  rw [hxy] at hval hgrad hscale₂
  have hi : r⁻¹ ≤ 4 := by
    rw [inv_le_iff_one_le_mul₀ hypos]
    change 1 ≤ 4 * ‖y‖
    linarith
  have hi0 : 0 ≤ r⁻¹ := (inv_pos.mpr hypos).le
  have hi₂ : r⁻¹ * r⁻¹ ≤ 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 4 + r⁻¹ by positivity)]
  obtain ⟨h0, h1, h2⟩ := hb x
  have hm : 0 ≤ max M 0 := le_max_right _ _
  have hM : M ≤ max M 0 := le_max_left _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [hval]
    linarith
  · rw [hgrad, norm_smul, Real.norm_of_nonneg hi0]
    calc
      _ ≤ 4 * max M 0 := mul_le_mul hi (h1.trans hM) (norm_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · rw [hscale₂]
    let L : E3 →L[ℝ] (E3 →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ g) x
    change ‖(r⁻¹ * r⁻¹) • L‖ ≤ _
    calc
      _ ≤ ‖r⁻¹ * r⁻¹‖ * ‖L‖ := ContinuousLinearMap.opNorm_smul_le _ L
      _ ≤ _ := by
        rw [Real.norm_of_nonneg (mul_nonneg hi0 hi0)]
        exact mul_le_mul hi₂ (h2.trans hM) L.opNorm_nonneg (by norm_num)
