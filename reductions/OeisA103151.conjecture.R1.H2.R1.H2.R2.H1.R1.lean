import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R2

/-!
Split H1 at k = 300.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1

open OeisA103151

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k % 2 = 0 → ¬ (12 * k + 5).Prime →
    (∀ u v : ℕ, u + v = k → (u < 32 ∨ v < 32) →
      ¬ ((6 * u + 5).Prime ∧ (12 * v + 1).Prime)) →
    ∃ u v : ℕ, u + v = k ∧
      32 ≤ u ∧ 32 ≤ v ∧ (6 * u + 5).Prime ∧ (12 * v + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k % 2 = 0 → ¬ (12 * k + 5).Prime →
    (∀ u v : ℕ, u + v = k → (u < 32 ∨ v < 32) →
      ¬ ((6 * u + 5).Prime ∧ (12 * v + 1).Prime)) →
    ∃ u v : ℕ, u + v = k ∧
      32 ≤ u ∧ 32 ≤ v ∧ (6 * u + 5).Prime ∧ (12 * v + 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R2_H1_R1
