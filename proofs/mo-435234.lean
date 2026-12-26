import OMAStatements.S_mo_435234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435234.main := by
  open Matrix S_mo_435234 Complex Fintype Function in
  refine ⟨?b, fun K _ _ _ n Φ η ↦ ⟨fun γ g ↦ sum_congr _ _ fun a ↦
    congrArg _ (sum_bijective _ (?b K n γ) _ _ (by simp)),
    fun u g ↦ ((Finset.mul_sum ..).trans (sum_equiv (.mulRight u⁻¹) _ _ fun a ↦ by
      simp [scalarGL, vecMul_smul, smul_smul]; ring)).symm⟩,
    by simp [mul_cpow_ofReal_nonneg, cpow_mul_ofReal_nonneg, ← ofReal_natCast]⟩
  exact fun K _ n γ ↦ bijective_iff_has_inverse.2 ⟨fun ξ ↦ ⟨ξ.1 ᵥ* ↑γ⁻¹,
    mt (congrArg (· ᵥ* γ.1)) (by simp [ξ.2])⟩, fun _ ↦ by simp, fun _ ↦ by simp⟩
