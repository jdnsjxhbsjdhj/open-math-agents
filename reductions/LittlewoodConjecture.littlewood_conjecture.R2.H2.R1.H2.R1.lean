import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1

/-!
Split tail 0 < M at M = 300.
-/

namespace OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 0 < M → M ≤ 300 → ∃ L : ℕ, ∀ D : ℕ, L ≤ D → 0 < D →
    ∀ a b : ℤ, 0 ≤ a → a < D → 0 ≤ b → b < D →
      (64 * (M : ℤ)^3) * |a - b| > D →
      ∃ n : ℕ, 0 < n ∧ ∃ p q : ℤ,
        (M : ℤ) * n * (|n * a - p * D| + n) * (|n * b - q * D| + n) ≤ (D : ℤ)^2

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → ∃ L : ℕ, ∀ D : ℕ, L ≤ D → 0 < D →
    ∀ a b : ℤ, 0 ≤ a → a < D → 0 ≤ b → b < D →
      (64 * (M : ℤ)^3) * |a - b| > D →
      ∃ n : ℕ, 0 < n ∧ ∃ p q : ℤ,
        (M : ℤ) * n * (|n * a - p * D| + n) * (|n * b - q * D| + n) ≤ (D : ℤ)^2

theorem main : H1 → H2 → OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 300
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_LittlewoodConjecture_littlewood_conjecture_R2_H2_R1_H2_R1
