import OMAReductions.R_OeisA262824_conjecture_2_R1_H2_R2

/-!
Split tail 1000000 ≤ n at n = 1001000.
-/

namespace OMA.R_OeisA262824_conjecture_2_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000000 ≤ n → n ≤ 1001000 → (∀ d : ℕ, 1 < d → ¬ d ^ 12 ∣ n) →
    (¬ ∃ w x z : ℕ, n = w ^ 2 + x ^ 3 + z ^ 4) →
    ∃ y : ℕ, 0 < y ∧ 2 * y ^ 3 ≤ n ∧
      ∃ w x z : ℕ, n - 2 * y ^ 3 = w ^ 2 + x ^ 3 + z ^ 4

def H2 : Prop :=
  ∀ n : ℕ, 1001000 < n → (∀ d : ℕ, 1 < d → ¬ d ^ 12 ∣ n) →
    (¬ ∃ w x z : ℕ, n = w ^ 2 + x ^ 3 + z ^ 4) →
    ∃ y : ℕ, 0 < y ∧ 2 * y ^ 3 ≤ n ∧
      ∃ w x z : ℕ, n - 2 * y ^ 3 = w ^ 2 + x ^ 3 + z ^ 4

theorem main : H1 → H2 → OMA.R_OeisA262824_conjecture_2_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA262824_conjecture_2_R1_H2_R2_H2_R1
