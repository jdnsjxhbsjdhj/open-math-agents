import OMAReductions.R_oeis_a343564_R1_H2_R1

/-!
Split tail 8312 < n at n = 9312.
-/

namespace OMA.R_oeis_a343564_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 8312 < n → n ≤ 9312 → (¬ ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p) →
    (¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₁ < p₂ ∧ p₂ < n ∧ n < 2 * p₁) →
    (¬ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₃.Prime ∧ (2 * n - p₃).Prime ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n ∧ n < 3 * p₁) →
    n < OMA.S_oeis_a343564.a n

def H2 : Prop :=
  ∀ n : ℕ, 9312 < n → (¬ ∃ p : ℕ, p.Prime ∧ (2 * n - p).Prime ∧ p < n ∧ 2 * n < 3 * p) →
    (¬ ∃ p₁ p₂ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₁ < p₂ ∧ p₂ < n ∧ n < 2 * p₁) →
    (¬ ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ (2 * n - p₁).Prime ∧ p₂.Prime ∧ (2 * n - p₂).Prime ∧
        p₃.Prime ∧ (2 * n - p₃).Prime ∧ p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < n ∧ n < 3 * p₁) →
    n < OMA.S_oeis_a343564.a n

theorem main : H1 → H2 → OMA.R_oeis_a343564_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 9312
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343564_R1_H2_R1_H2_R1
