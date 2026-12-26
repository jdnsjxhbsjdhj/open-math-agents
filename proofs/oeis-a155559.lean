import OMAStatements.S_oeis_a155559
import Mathlib

-- Credit: @dk8827

open OMA.S_oeis_a155559

private theorem O (j : ℕ) : orderOf (3 : ZMod (2 ^ (j + 3))) = 2 ^ (j + 1) := by
  have h (j : ℕ) : orderOf (9 : ZMod (2 ^ (j + 3))) = 2 ^ j := by
    convert ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 3 (by simp) (by simp) 1 (by simp) j
      using 2
    norm_num
  have e (j : ℕ) : (9 : ZMod (2 ^ (j + 3))) = 3 ^ 2 := by norm_num
  apply orderOf_eq_prime_pow
  · cases j with
    | zero => decide
    | succ j =>
      intro h3
      have := orderOf_dvd_of_pow_eq_one (x := (9 : ZMod (2 ^ (j + 1 + 3)))) (n := 2 ^ j)
        (by rw [e, ← pow_mul, ← pow_succ']; exact h3)
      rw [h] at this
      exact absurd (Nat.le_of_dvd (by positivity) this) (by simp [pow_succ])
  · rw [show 2 ^ (j + 1) = 2 * 2 ^ j from pow_succ' 2 j, pow_mul, ← e, ← h j]
    exact pow_orderOf_eq_one _

theorem OMA.solution : type_of% @OMA.S_oeis_a155559.main := by
  rintro (_ | n)
  · have : orderOf (3 : ZMod 4) = 2 := orderOf_eq_prime (by decide) (by decide)
    simp [a, A131577, A090129, O 0, this]
  · simp [a, A131577, A090129, O (n + 1), O n]
    omega
