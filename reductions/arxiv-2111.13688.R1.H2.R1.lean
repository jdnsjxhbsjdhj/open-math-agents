import OMAReductions.R_arxiv_2111_13688_R1

/-!
Split tail 3 ≤ d at d = 303.
-/

namespace OMA.R_arxiv_2111_13688_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 303 → ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

def H2 : Prop :=
  ∀ d : ℕ, 303 < d → ∃ N : ℕ, 1 ≤ N ∧ ∀ w : Fin (d + 1) → ℝ, (∀ i, 0 < w i) →
      ∃ t : ℝ, 0 ≤ t ∧ (∃ i, t * w i ≤ (N : ℝ)) ∧
        ∀ i, (1 : ℝ) / ((d : ℝ) + 2) ≤ Int.fract (t * w i) ∧
          Int.fract (t * w i) ≤ 1 - 1 / ((d : ℝ) + 2)

theorem main : H1 → H2 → OMA.R_arxiv_2111_13688_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 303
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2111_13688_R1_H2_R1
