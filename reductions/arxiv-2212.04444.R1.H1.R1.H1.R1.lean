import OMAReductions.R_arxiv_2212_04444_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_arxiv_2212_04444_R1_H1_R1_H1_R1

open OMA.S_arxiv_2212_04444
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ p : ℝ, 0 < p →
    (∀ α : ℝ, 1 ≤ (k : ℝ) * |Real.cos α| ^ p + 2 * |Real.cos (α / 2)| ^ p) →
    ∀ X : Configuration (2 * k + 1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ p : ℝ, 0 < p →
    (∀ α : ℝ, 1 ≤ (k : ℝ) * |Real.cos α| ^ p + 2 * |Real.cos (α / 2)| ^ p) →
    ∀ X : Configuration (2 * k + 1), UnitConfiguration X →
      framePotential p (repeatedAxes k) ≤ framePotential p X

theorem main : H1 → H2 → OMA.R_arxiv_2212_04444_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_arxiv_2212_04444_R1_H1_R1_H1_R1
