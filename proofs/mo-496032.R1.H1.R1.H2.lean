import OMAReductions.R_mo_496032_R1_H1_R1

-- Step mo-496032.R1.H1.R1.H2: hypothesis H2 of reduction mo-496032.R1.H1.R1
-- Credit: @seionwon

open scoped Manifold ContDiff Topology
open OMA.S_mo_496032 Set Filter

theorem OMA.solution : OMA.R_mo_496032_R1_H1_R1.H2 := by
  intro S _ _ f g
  dsimp only
  intro hf hg hsec x v
  let φ : E2 → S := (extChartAt (𝓘(ℝ, E2)) x).symm
  let x₀ : E2 := (extChartAt (𝓘(ℝ, E2)) x) x
  let df : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x
  let dg : E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) g x
  have hφx₀ : φ x₀ = x := (extChartAt (𝓘(ℝ, E2)) x).left_inv (mem_extChartAt_source x)
  have hf_md : MDifferentiableAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x :=
    (hf.mdifferentiable (by simp)) x
  have hg_md : MDifferentiableAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) g x :=
    (hg.mdifferentiable (by simp)) x
  have hf_fderiv : HasFDerivAt (f ∘ φ) df x₀ := by
    have h1 : HasFDerivWithinAt (f ∘ φ) (fderivWithin ℝ (f ∘ φ) Set.univ x₀) Set.univ x₀ := by
      have hd := hf_md.differentiableWithinAt_writtenInExtChartAt
      simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp, modelWithCornersSelf_coe, Set.range_id, φ, x₀] using hd.hasFDerivWithinAt
    have hdf : df = fderivWithin ℝ (f ∘ φ) Set.univ x₀ := by
      simp only [df, mfderiv, hf_md, ↓reduceIte, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, Function.id_comp, modelWithCornersSelf_coe, Set.range_id, φ, x₀]
    rw [hdf]
    exact hasFDerivWithinAt_univ.mp h1
  have hg_fderiv : HasFDerivAt (g ∘ φ) dg x₀ := by
    have h1 : HasFDerivWithinAt (g ∘ φ) (fderivWithin ℝ (g ∘ φ) Set.univ x₀) Set.univ x₀ := by
      have hd := hg_md.differentiableWithinAt_writtenInExtChartAt
      simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp, modelWithCornersSelf_coe, Set.range_id, φ, x₀] using hd.hasFDerivWithinAt
    have hdg : dg = fderivWithin ℝ (g ∘ φ) Set.univ x₀ := by
      simp only [dg, mfderiv, hg_md, ↓reduceIte, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, Function.id_comp, modelWithCornersSelf_coe, Set.range_id, φ, x₀]
    rw [hdg]
    exact hasFDerivWithinAt_univ.mp h1
  have hline : HasDerivAt (fun t : ℝ => x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hf_deriv : HasDerivAt (fun t : ℝ => f (φ (x₀ + t • v))) (df v) 0 := by
    have hf0 : HasFDerivAt (f ∘ φ) df (x₀ + (0 : ℝ) • v) := by simpa using hf_fderiv
    exact hf0.comp_hasDerivAt (0 : ℝ) hline
  have hg_deriv : HasDerivAt (fun t : ℝ => g (φ (x₀ + t • v))) (dg v) 0 := by
    have hg0 : HasFDerivAt (g ∘ φ) dg (x₀ + (0 : ℝ) • v) := by simpa using hg_fderiv
    exact hg0.comp_hasDerivAt (0 : ℝ) hline
  have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono (0 : ℝ) fun t ht => ne_of_gt (Set.mem_Ioi.mp ht)
  have hf_slope : Tendsto (fun t : ℝ => t⁻¹ • (f (φ (x₀ + t • v)) - f x))
      (𝓝[>] (0 : ℝ)) (𝓝 (df v)) := by
    have h0 : f (φ (x₀ + (0 : ℝ) • v)) = f x := by simp [hφx₀]
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hf_deriv).mono_left hmono
    simpa only [zero_add, h0] using ht
  have hg_slope : Tendsto (fun t : ℝ => t⁻¹ • (g (φ (x₀ + t • v)) - g x))
      (𝓝[>] (0 : ℝ)) (𝓝 (dg v)) := by
    have h0 : g (φ (x₀ + (0 : ℝ) • v)) = g x := by simp [hφx₀]
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv).mono_left hmono
    simpa only [zero_add, h0] using ht
  have hL : Tendsto (fun t : ℝ =>
      ‖t⁻¹ • (g (φ (x₀ + t • v)) - g x) - t⁻¹ • (f (φ (x₀ + t • v)) - f x)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖dg v - df v‖) :=
    (hg_slope.sub hf_slope).norm
  have hR : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * ‖t⁻¹ • (f (φ (x₀ + t • v)) - f x)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * ‖df v‖)) :=
    hf_slope.norm.const_mul (1 / 2 : ℝ)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := Set.mem_Ioi.mp ht
  rw [← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le),
    ← mul_assoc, mul_comm (1 / 2 : ℝ) t⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hsec (φ (x₀ + t • v)) x) (inv_nonneg.mpr htpos.le)
