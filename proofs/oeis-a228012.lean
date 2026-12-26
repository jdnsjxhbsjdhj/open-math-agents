import OMAStatements.S_oeis_a228012

open OMA.S_oeis_a228012 PowerSeries

-- Peel off a multiple of four before performing the two ceiling divisions.
private theorem value (q r : ℕ) (h : 5 ≤ 4*q+r) :
    a (4*q+r) = 4*q*q + q*(r+2*((r+1)/2)) + (((r+1)/2)*r+1)/2 := by
  unfold a
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [show (4*q+r+1)/2 = 2*q+(r+1)/2 by omega]
  rw [show (2*q+(r+1)/2)*(4*q+r)+1 =
    2*(4*q*q + q*(r+2*((r+1)/2))) + (((r+1)/2)*r+1) by ring,
    Nat.mul_add_div (by decide)]

private theorem period_four (z : ℂ) (hz : z^4 = 1) (q r : ℕ) :
    z^(4*q+r) = z^r := by rw [pow_add, pow_mul, hz, one_pow, one_mul]

private theorem closed (n : ℕ) (hn : 5 ≤ n) : (a n : ℂ) =
    (1 - (-1)^n + Complex.I * (-Complex.I)^n - Complex.I * Complex.I^n +
      n - (-1)^n*n + 2*(n : ℂ)^2) / 8 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4*q+r :=
    ⟨n/4, n%4, by omega, by omega⟩
  rw [value q r hn, period_four (-1) (by norm_num), period_four Complex.I Complex.I_pow_four,
    period_four (-Complex.I) (by rw [neg_pow, Complex.I_pow_four]; norm_num)]
  interval_cases r <;> push_cast <;> norm_num [pow_succ] <;> ring_nf

private theorem recurrence (m : ℕ) : -(a (m+12) : ℤ) + a (m+11) + a (m+10) - a (m+9) +
    a (m+8) - a (m+7) - a (m+6) + a (m+5) = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ m = 4*q+r :=
    ⟨m/4, m%4, by omega, by omega⟩
  simp (disch := omega) only [Nat.add_assoc, value]
  interval_cases r <;> norm_num <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a228012.main := by
  refine ⟨closed, ?_⟩
  have den : ((X : ℤ⟦X⟧) - 1)^3 * (X+1)^2 * (X^2+1) =
      C (-1)*X^0+C 1*X^1+C 1*X^2+C (-1)*X^3+C 1*X^4+C (-1)*X^5+C (-1)*X^6+C 1*X^7 := by
    simp only [map_one, map_neg]; ring
  have num : (X^2 * (X^9-2*X^7-X^6+X^5+X^4-3*X-1) : ℤ⟦X⟧) =
      C (-1)*X^2+C (-3)*X^3+C 1*X^6+C 1*X^7+C (-1)*X^8+C (-2)*X^9+C 1*X^11 := by
    simp only [map_one, map_neg, map_ofNat]; ring
  rw [den, num]
  ext n
  simp only [map_add, coeff_C_mul_X_pow]
  simp only [mul_add, map_add, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', coeff_mk]
  by_cases hn : n < 12
  · interval_cases n <;> norm_num [a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m+12 := ⟨n-12, by omega⟩
    have h := recurrence m
    simp
    linarith
