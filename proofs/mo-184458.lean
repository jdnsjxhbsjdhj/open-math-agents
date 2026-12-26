import OMAStatements.S_mo_184458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184458.main := by
  refine ⟨fun R _ n A B ↦ Matrix.det_mul A B, ?_, ?_, ?_⟩
  · intro p n _ A B hA hB
    rw [Matrix.det_mul, padicValInt.mul hA hB]
  · intro p n _ U J hJ
    have hmul : U.1.det * U⁻¹.1.det = 1 := by
      rw [← Matrix.det_mul, show U.1 * U⁻¹.1 = 1 from congrArg Units.val (mul_inv_cancel U),
        Matrix.det_one]
    have hpm : U.1.det = 1 ∨ U.1.det = -1 :=
      Int.isUnit_iff.mp ⟨⟨U.1.det, U⁻¹.1.det, hmul, by rwa [mul_comm]⟩, rfl⟩
    have hU0 : padicValInt p U.1.det = 0 := by
      rcases hpm with h | h
      · simp [h]
      · rw [h]; change padicValNat p (-1 : ℤ).natAbs = 0; simp
    have hUne : U.1.det ≠ 0 := by rcases hpm with h | h <;> simp [h]
    refine ⟨hpm, hU0, ?_⟩
    rw [Matrix.det_mul, padicValInt.mul hUne hJ, hU0, zero_add]
  · intro p _ d hd
    have hq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hnorm := Padic.norm_eq_zpow_neg_valuation (p := p) (show (d : ℚ_[p]) ≠ 0 by exact_mod_cast hd)
    rw [hnorm]
    congr 2
    exact Padic.valuation_intCast d
