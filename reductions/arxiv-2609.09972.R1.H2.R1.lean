import OMAReductions.R_arxiv_2609_09972_R1

/-!
Split tail 2 ≤ d at d = 302.
-/

namespace OMA.R_arxiv_2609_09972_R1_H2_R1

open OMA.S_arxiv_2609_09972 MeasureTheory
open scoped ENNReal NNReal

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → ∃ (r : ℝ≥0) (C q : ℝ),
      survivalThreshold d < (r : ℝ≥0∞) ∧
      0 ≤ C ∧ 0 ≤ q ∧ ((2 * d - 1 : ℕ) : ℝ) * q < 1 ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Site d),
        p 0 = 0 → Function.Injective p →
        (∀ i j, i.val + 1 = j.val → Nearest (p i) (p j)) →
        clockLaw d {w | ∀ i, Survives w r (p i)} ≤ ENNReal.ofReal (C * q ^ n)

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → ∃ (r : ℝ≥0) (C q : ℝ),
      survivalThreshold d < (r : ℝ≥0∞) ∧
      0 ≤ C ∧ 0 ≤ q ∧ ((2 * d - 1 : ℕ) : ℝ) * q < 1 ∧
      ∀ (n : ℕ) (p : Fin (n + 1) → Site d),
        p 0 = 0 → Function.Injective p →
        (∀ i j, i.val + 1 = j.val → Nearest (p i) (p j)) →
        clockLaw d {w | ∀ i, Survives w r (p i)} ≤ ENNReal.ofReal (C * q ^ n)

theorem main : H1 → H2 → OMA.R_arxiv_2609_09972_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2609_09972_R1_H2_R1
