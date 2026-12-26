import OMAReductions.R_oeis_a303120_R1
import Mathlib

/-! The closed form `a(n) = n ^ 2 (-4 + 3 (1 + (-1) ^ n) n ^ 2 + 4 n ^ 4) / 48` holds for every `n`
(sum of `i (N - i)` by induction, then the two parities of `n`); substituting it for the thirteen
terms, the order-12 recurrence is a polynomial identity in `n` and `(-1) ^ n`. -/

namespace OMA.Helpers.A303120H2

theorem sum_q (N : ℕ) : ∀ m : ℕ, m ≤ N →
    (∑ i ∈ Finset.Icc 1 m, ((i * (N - i) : ℕ) : ℚ)) =
      (N : ℚ) * m * (m + 1) / 2 - (m : ℚ) * (m + 1) * (2 * m + 1) / 6 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring

theorem closed (n : ℕ) :
    (OMA.S_oeis_a303120.a n : ℚ) = (n : ℚ) ^ 2 * (-4 + 3 * (1 + (-1) ^ n) * (n : ℚ) ^ 2 + 4 * (n : ℚ) ^ 4) / 48 := by
  unfold OMA.S_oeis_a303120.a
  rw [Nat.cast_sum, sum_q (n ^ 2) (n ^ 2 / 2) (Nat.div_le_self _ _)]
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hm : (t + t) ^ 2 / 2 = 2 * t ^ 2 := by
      rw [show (t + t) ^ 2 = 2 * (2 * t ^ 2) by ring]; omega
    rw [hm, Even.neg_one_pow ⟨t, rfl⟩]
    push_cast
    ring
  · have hm : (2 * t + 1) ^ 2 / 2 = 2 * t ^ 2 + 2 * t := by
      rw [show (2 * t + 1) ^ 2 = 2 * (2 * t ^ 2 + 2 * t) + 1 by ring]; omega
    rw [hm, Odd.neg_one_pow ⟨t, rfl⟩]
    push_cast
    ring
end OMA.Helpers.A303120H2

open OMA.Helpers.A303120H2 in
theorem OMA.solution : OMA.R_oeis_a303120_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  simp (disch := omega) [Nat.add_sub_assoc]
  apply @Int.cast_injective ℚ
  push_cast
  simp only [closed]
  push_cast
  ring
