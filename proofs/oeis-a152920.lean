import OMAStatements.S_oeis_a152920

-- Credit: @mk1over137-source
-- ORCID iD: https://orcid.org/0009-0008-0270-2045
-- First proof and coefficient expansion by @cclyles (PR #25392).
-- Statement and consecutive-binomial observation by @KoaOkano.
-- Source: https://oeis.org/A152920 and https://oeis.org/A193844

open Finset Polynomial OMA.S_oeis_a152920

theorem OMA.solution : type_of% @OMA.S_oeis_a152920.main := by
  intro n p
  have r : rectangular n p = ∑ i ∈ range (n + 1), ((p + i).choose p : ℚ) * 2 ^ i := by
    rw [rectangular, finsetSum_coeff, show n + p + 1 = p + (n + 1) by ring, sum_range_add,
      sum_eq_zero fun j hj => by simp [coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (mem_range.1 hj)]]
    simp [coeff_X_add_C_pow, mul_comm]
  rw [r, weighted, div_eq_iff (by positivity), sum_mul]
  -- Each part has a vanishing endpoint. Shift only the second part.
  simp_rw [triangle, show ∀ a b x y : ℚ, a * (b * (x - y/2)) =
    a * b * (x - y) + a * b * (y/2) by intros; ring]
  rw [sum_add_distrib, sum_range_succ, sum_range_succ' (n := n + 1)]
  simp only [Nat.cast_succ, Nat.cast_zero, sub_self, mul_zero, zero_div, add_zero]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h := Nat.choose_mul_succ_eq (p + k) p
  rw [Nat.add_assoc, Nat.add_sub_cancel_left] at h
  qify at h
  rw [pow_succ]
  linear_combination -(2 : ℚ)^k * h
