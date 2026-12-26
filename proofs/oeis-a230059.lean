import OMAStatements.S_oeis_a230059

-- Proof of the generating function of A230059. The product (1-X)(1-X^2)(1-X^3) is
-- 1 - X - X^2 + X^4 + X^5 - X^6, so coefficient n of the left side is a recurrence in a.
-- For n < 8 the coefficients are checked directly. For n >= 8 the recurrence is an
-- identity of floor divisions, checked residue class by residue class modulo 12.

namespace OMA.P_oeis_a230059

theorem sq_shift (m j : ℕ) : (m + j) ^ 2 = m ^ 2 + 2 * j * m + j ^ 2 := by ring

theorem key (m : ℕ) (h1 : 1 ≤ m) :
    ((m + 6) ^ 2 - 1) / 12 + ((m + 2) ^ 2 - 1) / 12 + ((m + 1) ^ 2 - 1) / 12 =
      ((m + 5) ^ 2 - 1) / 12 + ((m + 4) ^ 2 - 1) / 12 + (m ^ 2 - 1) / 12 := by
  rw [sq_shift m 6, sq_shift m 2, sq_shift m 1, sq_shift m 5, sq_shift m 4]
  have hm : m ^ 2 % 12 = (m % 12) ^ 2 % 12 := by rw [Nat.pow_mod]
  have hr : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have hle : m ≤ m ^ 2 := by nlinarith
  generalize m ^ 2 = M at *
  generalize hr' : m % 12 = r at hm hr
  interval_cases r <;> norm_num at hm <;> omega

end OMA.P_oeis_a230059

open PowerSeries OMA.S_oeis_a230059 in
theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := by
  have hP : ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3) : PowerSeries ℤ) =
      1 - X ^ 1 - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6 := by ring
  have hR : (X ^ 5 * (1 + X - X ^ 2) : PowerSeries ℤ) = X ^ 5 + X ^ 6 - X ^ 7 := by ring
  rw [hP, hR]
  ext n
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_X_pow_mul', coeff_mk,
    coeff_X_pow]
  rcases Nat.lt_or_ge n 8 with h | h
  · interval_cases n <;> simp [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have k := OMA.P_oeis_a230059.key (m + 1) (by omega)
    simp only [show m + 1 + 6 = m + 7 by omega, show m + 1 + 2 = m + 3 by omega,
      show m + 1 + 1 = m + 2 by omega, show m + 1 + 5 = m + 6 by omega,
      show m + 1 + 4 = m + 5 by omega] at k
    have e1 : 1 ≤ m + 8 := by omega
    have e2 : 2 ≤ m + 8 := by omega
    have e4 : 4 ≤ m + 8 := by omega
    have e5 : 5 ≤ m + 8 := by omega
    have e6 : 6 ≤ m + 8 := by omega
    simp only [e1, e2, e4, e5, e6, if_true, show m + 8 ≠ 5 by omega, show m + 8 ≠ 6 by omega,
      show m + 8 ≠ 7 by omega, if_false, a, show m + 8 - 1 = m + 7 by omega,
      show m + 7 - 1 = m + 6 by omega, show m + 8 - 2 - 1 = m + 5 by omega,
      show m + 8 - 4 - 1 = m + 3 by omega, show m + 8 - 5 - 1 = m + 2 by omega,
      show m + 8 - 6 - 1 = m + 1 by omega]
    omega
