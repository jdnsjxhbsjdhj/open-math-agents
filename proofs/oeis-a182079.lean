import OMAStatements.S_oeis_a182079

-- Credit: @science-prince (shorter proof)
-- OEIS A182079, generating function proposed by Colin Barker and proved by Sela Fried.
-- Adapted under Apache-2.0 from lefttosolve2/open-math-agents, proofs/oeis-a182079.lean.
-- Statement and first proof by ivillar (#9219, #10450), shortened by VashaTS (#41482)
-- and vubui (#46853). This revision normalizes the product before extracting coefficients.

open PowerSeries OMA.S_oeis_a182079

theorem OMA.solution : type_of% @OMA.S_oeis_a182079.main := by
  have e (n : ℕ) : a n = n * ((n - 1 : ℤ) / 2) / 3 := by
    have h := Rat.floor_intCast_div_natCast (n - 1) 2
    push_cast at h
    simpa [a, h] using Rat.floor_intCast_div_natCast (n * ((n - 1) / 2)) 3
  have s (k : ℕ) : a (k + 6) = a k + 2 * k + 4 + k % 2 := by
    push_cast [e, show (k + 6 - 1 : ℤ) / 2 = (k - 1) / 2 + 3 by omega]
    ring_nf
    omega
  -- Normalize the entire identity so that each shifted series is a separate monomial.
  ring_nf
  ext n
  simp [coeff_mul_X_pow', coeff_X_pow]
  rcases n with _|_|_|_|_|_|_|_|_|m
  iterate 9 simp [e]
  simp [s]
  omega
