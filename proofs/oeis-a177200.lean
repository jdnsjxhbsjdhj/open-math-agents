import OMAStatements.S_oeis_a177200

/-
OEIS A177200, R. J. Mathar's recurrence for Richard Choulet's convolution sequence.
Statement and first Lean proof by @jleguina (#13786 and #22251).
Adapted from @baejh3333-del, @VashaTS, @colorcatalyst and @bepolabs
(#30241, #50667, #61003, #117444, Apache-2.0).
Source: https://github.com/lefttosolve2/open-math-agents/blob/e163a8a8b002557fd045e360d29aba5a088f4b23/proofs/oeis-a177200.lean
Related work: @qitanda (#269797) combines the two coefficient checks.
This version by @science-prince takes second differences of the convolution
residual itself, inspired by the A177198 argument in #281969.
-/

open OMA.S_oeis_a177200 PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a177200.main := by
  let A := mk a
  let F := 1 + 8*X + X*(A*A) - A
  let B := 1 - X - 2*X*(1-X)*A
  let G : ℤ⟦X⟧ := 1 - 6*X - 23*X^2 + 64*X^3 - 32*X^4
  -- F has coefficients 0, 0, 1, 2, 3, ... . Its second difference is a single monomial.
  have q : F - 2*(X*F) + X^2*F = X^2 := by
    ext (_|_|_|_|n) <;>
      simp [← map_ofNat C, -eq_intCast, F, A, a, coeff_X_pow_mul', coeff_mul _ (mk a),
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range] <;> ring
  have s : B*B = G := by
    unfold B G
    unfold F at q
    linear_combination 4*X*q
  intro n hn
  obtain ⟨_|m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  · decide +kernel
  have h := congrArg (coeff (m+6)) (show 2*G*d⁄dX ℤ B = d⁄dX ℤ G * B by rw [← s]; simp; ring)
  simp [← map_ofNat C, A, B, G, add_mul, sub_mul, mul_assoc, coeff_X_pow_mul',
    coeff_derivative, coeff_X, -eq_intCast] at h ⊢
  linarith only [h]
