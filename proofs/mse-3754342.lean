import OMAStatements.S_mse_3754342

-- The merged proof uses the same fixed-point idea with inputs 2 and 2.
-- At 1/1 every appended digit is zero, so the quotient is the constant function 1.
open OMA.S_mse_3754342 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3754342.main) := by
  intro h
  have floor_pow (n : ℕ) := Int.floor_intCast (R := ℝ) (10 ^ n)
  push_cast at floor_pow
  have fixed n : denominator 1 1 n = 1 := by
    induction n <;> simp [denominator, decimalDigit, *]
    simp [pow_succ]
  have constant n : quotient 1 1 n = 1 := by simp [quotient, fixed]
  simpa [funext constant, tendsto_const_nhds_iff] using h 1 1 (by decide) (by decide)
