import OMAReductions.R_oeis_a084162_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a084162_R2_H1_R1

open OMA.S_oeis_a084162

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r = 2 ∨ r % 4 = 1) ∧ r < p ∧
      (p : ℝ) - r < 2 * Real.log p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r = 2 ∨ r % 4 = 1) ∧ r < p ∧
      (p : ℝ) - r < 2 * Real.log p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a084162_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a084162_R2_H1_R1
