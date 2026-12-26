import OMAReductions.R_arxiv_2207_02509_R1_H3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_arxiv_2207_02509_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 8 = 1 →
    (∃ q y : ℚ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ y ^ 2 = 2 * (p : ℚ) * (q ^ 4 + 1)) →
      ∃ t z : ℚ, t ≠ 0 ∧ z ≠ 0 ∧
        z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 8 = 1 →
    (∃ q y : ℚ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ y ^ 2 = 2 * (p : ℚ) * (q ^ 4 + 1)) →
      ∃ t z : ℚ, t ≠ 0 ∧ z ≠ 0 ∧
        z ^ 2 = (p : ℚ) * ((t ^ 2 - 2 * t - 1) * (t ^ 2 + 2 * t - 1))

theorem main : H1 → H2 → OMA.R_arxiv_2207_02509_R1_H3_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_arxiv_2207_02509_R1_H3_R1_H2_R1
