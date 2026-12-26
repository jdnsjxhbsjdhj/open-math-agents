import OMAReductions.R_OeisA233566_conjecture_1_R1_H2_R1

/-!
Split H1 interval 10000 < n at n = 11000.
-/

namespace OMA.R_OeisA233566_conjecture_1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 11000 → Even n →
    ¬ Nat.Prime (2 * (n - 2).totient - 1) →
    ¬ (Nat.Prime (n - 3) ∧ Nat.Prime (2 * (n - 3) - 1)) →
    ∃ p m : ℕ, p.Prime ∧ Odd m ∧ 3 < m ∧ n = p + m ∧
      Nat.Prime (p * m.totient - 1)

def H2 : Prop :=
  ∀ n : ℕ, 11000 < n → Even n →
    ¬ Nat.Prime (2 * (n - 2).totient - 1) →
    ¬ (Nat.Prime (n - 3) ∧ Nat.Prime (2 * (n - 3) - 1)) →
    ∃ p m : ℕ, p.Prime ∧ Odd m ∧ 3 < m ∧ n = p + m ∧
      Nat.Prime (p * m.totient - 1)

theorem main : H1 → H2 → OMA.R_OeisA233566_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 11000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA233566_conjecture_1_R1_H2_R1_H1_R1
