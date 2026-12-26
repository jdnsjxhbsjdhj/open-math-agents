import OMAReductions.R_OeisA234246_conjecture_5_R1_H2_R1

/-!
Split H1 interval 407 < n at n = 707.
-/

namespace OMA.R_OeisA234246_conjecture_5_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 407 < n → n ≤ 707 → Even n →
    (¬ IsSquare ((n - 1).totient + 1)) →
    (¬ IsSquare ((n - 2).totient + 1)) →
    (∀ a b : ℕ, 0 < a → 0 < b → a + b = n → b.totient ≠ a.totient + 2) →
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a + b = n ∧ a.totient ≤ b.totient ∧
      4 * (a.totient + b.totient) ≤ (b.totient - a.totient) ^ 2 ∧
      IsSquare (a.totient * b.totient + 1)

def H2 : Prop :=
  ∀ n : ℕ, 707 < n → Even n →
    (¬ IsSquare ((n - 1).totient + 1)) →
    (¬ IsSquare ((n - 2).totient + 1)) →
    (∀ a b : ℕ, 0 < a → 0 < b → a + b = n → b.totient ≠ a.totient + 2) →
    ∃ a b : ℕ, 2 < a ∧ 2 < b ∧ a + b = n ∧ a.totient ≤ b.totient ∧
      4 * (a.totient + b.totient) ≤ (b.totient - a.totient) ^ 2 ∧
      IsSquare (a.totient * b.totient + 1)

theorem main : H1 → H2 → OMA.R_OeisA234246_conjecture_5_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 707
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA234246_conjecture_5_R1_H2_R1_H1_R1
