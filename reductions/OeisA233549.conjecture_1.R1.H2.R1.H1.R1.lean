import OMAReductions.R_OeisA233549_conjecture_1_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_OeisA233549_conjecture_1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → 10000000 < 2 * m →
    ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) →
    ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) →
    ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧
      Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 10000000 < 2 * m →
    ¬ Nat.Prime ((2 * m - 2).totient ^ 4 + 1) →
    ¬ ((2 * m - 1).Prime ∧ Nat.Prime ((2 * m - 2) ^ 4 + 1)) →
    ∃ i j : ℕ, i + j + 2 = m ∧ (2 * i + 1).Prime ∧
      Nat.Prime (256 * (i * ((2 * j + 3).totient / 2)) ^ 4 + 1)

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA233549_conjecture_1_R1_H2_R1_H1_R1
