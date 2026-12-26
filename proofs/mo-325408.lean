import OMAStatements.S_mo_325408
import Mathlib

open OMA.S_mo_325408

theorem OMA.solution : type_of% @OMA.S_mo_325408.main := by
  intro a d q C k hq hq1 hc h
  have hs := (summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hq])).mul_left C
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, abs_abs, abs_div, abs_of_pos hn.1, div_eq_mul_one_div]
  calc
    _ ≤ q^n * (C * (n : ℝ)^k) :=
      mul_le_mul hn.2.2 hn.2.1 (by have := hn.1; positivity) (by positivity)
    _ = _ := by ring
