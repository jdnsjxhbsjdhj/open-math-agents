import OMAReductions.R_oeis_a020665_R1_H1_R1

-- Credit: @pankajarm
-- https://oeis.org/A020665, statement by @bear20252026.
-- Reuse digit_succ from the parent reduction by @Value-DD (#126231).
-- Shorter proof by KoaOkano.
open OMA.R_oeis_a020665_R1

theorem OMA.solution : OMA.R_oeis_a020665_R1_H1_R1.H1 := by
  intro x j
  induction j generalizing x with
  | zero =>
    intro hx hr
    simp only [pow_zero, Nat.zero_add, pow_one] at hx hr
    exact digit_zero x hx (by omega)
  | succ j ih =>
    intro hx hr
    apply digit_succ x 0 (lt_of_lt_of_le (by positivity) hx)
    apply ih
    · rw [pow_succ] at hx
      exact (Nat.le_div_iff_mul_le (by decide)).mpr hx
    · rw [← Nat.mod_mul_left_div_self]
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
      simpa only [pow_succ] using hr
