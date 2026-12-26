import OMAReductions.R_oeis_a237121_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a237121_R1_H1_R1

open OMA.S_oeis_a237121

def H1 : Prop :=
  ∀ p r : ℕ, p ≤ 300 → p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →
    p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    ∃ q : ℕ, q.Prime ∧ 2 * q < p ∧
      ¬ IsSquare ((partitionNumber q : ℕ) : ZMod p) ∧ ((partitionNumber q : ℕ) : ZMod p) ≠ -1

def H2 : Prop :=
  ∀ p r : ℕ, 300 < p → p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →
    p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    ∃ q : ℕ, q.Prime ∧ 2 * q < p ∧
      ¬ IsSquare ((partitionNumber q : ℕ) : ZMod p) ∧ ((partitionNumber q : ℕ) : ZMod p) ≠ -1

theorem main : H1 → H2 → OMA.R_oeis_a237121_R1.H1 := by
  intro h1 h2 p r
  by_cases hle : p ≤ 300
  · exact h1 p r hle
  · exact h2 p r (by omega)

end OMA.R_oeis_a237121_R1_H1_R1
