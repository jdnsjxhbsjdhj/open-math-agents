import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → 3000 < p → 10 ^ 10 < p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 11 ≤ p → p < 4 * 10 ^ 18 → 3000 < p → 10 ^ 10 < p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < p + Real.log p ^ 2

theorem main : H1 → H2 → OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H2_R1
