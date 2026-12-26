import OMAStatements.S_mo_373898
import Mathlib

open Real intervalIntegral Filter in
theorem OMA.solution : type_of% @OMA.S_mo_373898.main := by
  refine ⟨fun β r hβ hr => ?_, fun β r hβ hr => ?_,
    fun β hβ => (and_iff_left_of_imp fun h => ?_).2 fun ε hε _ => ?_,
    (and_iff_left_of_imp fun h => ?_).2 fun ε hε _ => ?_⟩
  · -- (1) geodesic cone radius r ^ β and cone angle 2 π β, via `integral_rpow`
    simp only [integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < β - 1)), sub_add_cancel,
      mul_div_cancel₀ _ hβ.ne', rpow_sub_one hr.ne']
    exact ⟨by simp, ((continuous_const.fun_sub (continuous_rpow_const hβ.le)).tendsto' 0 _
      (by simp [hβ.ne'])).mono_left nhdsWithin_le_nhds, by field⟩
  · -- (2) radial Laplacian of r ^ (2 β)
    rw [deriv_rpow_const', ((hasDerivAt_id' r).fun_mul
      ((hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul _)).deriv]
    simp only [rpow_sub hr, rpow_one, rpow_two]
    exact ⟨by field, by positivity⟩
  · -- (3) limit of the cone volume integral, from the closed form
    exact (((continuous_const.fun_mul (continuous_const.fun_sub (continuous_rpow_const (by positivity)))).tendsto'
      0 _ (by simp [hβ.ne'])).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT one_pos) fun ε hε => (h ε hε.1 hε.2).symm)
  · -- (3) closed form, via `integral_rpow` after rewriting the integrand on [ε, 1]
    rw [integral_congr (g := fun x => β ^ 2 * x ^ (2 * β - 1)) fun x hx => ?_, integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < 2 * β - 1))]
    · simp only [sub_add_cancel, one_rpow]
      field
    · have := (lt_inf_iff.2 ⟨hε, one_pos⟩).trans_le hx.1
      simp only [rpow_sub this, rpow_one, rpow_two]
      field
  · -- (4) limit of the integral of r log r, from the closed form
    exact ((Continuous.tendsto' (f := fun ε => -(1 / 4) - (ε * (ε * log ε) / 2 - ε ^ 2 / 4)) (by fun_prop)
      0 _ (by simp)).mono_left nhdsWithin_le_nhds).congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT one_pos) fun ε hε => by simp only [h ε hε.1 hε.2]; ring)
  · -- (4) closed form, by the fundamental theorem of calculus
    rw [integral_eq_sub_of_hasDerivAt (f := fun x => x ^ 2 / 2 * log x - x ^ 2 / 4) (fun x hx => ?_)
      (continuous_mul_log.intervalIntegrable _ _)]
    · simp
    · have := (lt_inf_iff.2 ⟨hε, one_pos⟩).trans_le hx.1
      exact (((hasDerivAt_pow 2 x).div_const 2).fun_mul (hasDerivAt_log this.ne')).fun_sub
        ((hasDerivAt_pow 2 x).div_const 4) |>.congr_deriv (by field)
