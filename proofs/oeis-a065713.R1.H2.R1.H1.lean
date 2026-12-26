import OMAReductions.R_oeis_a065713_R1_H2_R1
import Mathlib

open OMA.S_oeis_a065713

private lemma four_pow_mod_ten : ∀ n : ℕ, 0 < n → 4 ^ n % 10 = 4 ∨ 4 ^ n % 10 = 6
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => Or.inl (by decide)
  | m + 2, _ => by
    have ih := four_pow_mod_ten (m + 1) (by omega)
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h4 | h6
    · rw [h4]; decide
    · rw [h6]; decide

theorem OMA.solution : OMA.R_oeis_a065713_R1_H2_R1.H1 := by
  intro n hn hle
  have hpos : 0 < 4 ^ n := by positivity
  have hdig : Nat.digits 10 (4 ^ n) = (4 ^ n % 10) :: Nat.digits 10 (4 ^ n / 10) :=
    Nat.digits_def' (by decide) hpos
  have ha4 : 4 ≤ a n := by
    unfold a
    rw [hdig, List.sum_cons]
    rcases four_pow_mod_ten n hn with h4 | h6 <;> omega
  have hpow : 4 ^ 4 ≤ 4 ^ a n := Nat.pow_le_pow_right (by decide) ha4
  omega
