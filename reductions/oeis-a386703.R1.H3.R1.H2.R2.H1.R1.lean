import OMAReductions.R_oeis_a386703_R1_H3_R1_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a386703_R1_H3_R1_H2_R2_H1_R1

open OMA.S_oeis_a386703

def H1 : Prop :=
  ∀ n a m : ℕ, n ≤ 300 → 4096 < n → 2 ≤ a → ¬ 2 ∣ m → q n = 2 ^ a * m →
    2 ^ a ∣ p n - 1 → Squarefree m →
    ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ ¬ l ∣ p n - 1

def H2 : Prop :=
  ∀ n a m : ℕ, 300 < n → 4096 < n → 2 ≤ a → ¬ 2 ∣ m → q n = 2 ^ a * m →
    2 ^ a ∣ p n - 1 → Squarefree m →
    ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ ¬ l ∣ p n - 1

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1_H3_R1_H2_R2.H1 := by
  intro h1 h2 n a m
  by_cases h : n ≤ 300
  · exact h1 n a m h
  · exact h2 n a m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a386703_R1_H3_R1_H2_R2_H1_R1
