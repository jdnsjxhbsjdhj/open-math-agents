import OMAStatements.S_oeis_a152933

open Nat OMA.S_oeis_a152933 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a152933.main := by
  let r := √(4525 : ℝ)
  have hs : r ^ 2 = 4525 := Real.sq_sqrt (by norm_num)
  have h0 : r ≠ 0 := by positivity
  have E (k : ℕ) : a (k + 1) = (9 + 594 / r) * ((67 + r) / 2) ^ k + (9 - 594 / r) * ((67 - r) / 2) ^ k := by
    norm_num [a, RR, SS, lamb, delt, dd, aa, bb, cc, lucR, fibR, fib_add_two]
    rw [show 2 * ((67 + r) * (1 / 2)) - 46 - 21 = r by ring]; field_simp; ring
  have R (k : ℕ) : a (k + 3) = 67 * a (k + 2) + 9 * a (k + 1) := by
    rw [E, E, E]
    linear_combination ((9 + 594 / r) * ((67 + r) / 2) ^ k + (9 - 594 / r) * ((67 - r) / 2) ^ k) / 4 * hs
  have a1 : a 1 = 18 := by rw [show 1 = 0 + 1 from rfl, E]; ring
  have a2 : a 2 = 1197 := by rw [show 2 = 1 + 1 from rfl, E]; field_simp; ring
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    simpa using R k
  suffices mk a * (1 - X ^ 1 * 67 - X ^ 2 * 9) = X ^ 1 * 18 - X ^ 2 * 9 by
    convert this using 1 <;> ring
  simp only [← map_ofNat (C (R := ℝ))]
  ext (_ | _ | _ | m) <;>
    simp only [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  all_goals try (norm_num [a1, a2, show a 0 = 0 from if_pos rfl]; done)
  rw [show m + 1 + 1 + 1 = m + 3 from rfl]; simp; rw [R]; ring
