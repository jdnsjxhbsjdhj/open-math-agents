import OMAReductions.R_oeis_a239963_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a239963_R2_H1_R1

open OMA.S_oeis_a239963

def H1 : Prop :=
  ∀ p r : ℕ, p ≤ 300 → p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →
    p % 5 ≠ 2 → p % 5 ≠ 3 → p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧
      ¬ IsSquare ((k * (k + 1) / 2 : ℕ) : ZMod p) ∧ ((k * (k + 1) / 2 : ℕ) : ZMod p) ≠ -1

def H2 : Prop :=
  ∀ p r : ℕ, 300 < p → p.Prime → r.Prime → p = 2*r+1 → 7 < p → p % 8 = 7 →
    p % 5 ≠ 2 → p % 5 ≠ 3 → p % 7 ≠ 1 → p % 7 ≠ 2 → p % 7 ≠ 4 →
    ∃ k : ℕ, 0 < k ∧ k * (k + 1) / 2 < p ∧
      ¬ IsSquare ((k * (k + 1) / 2 : ℕ) : ZMod p) ∧ ((k * (k + 1) / 2 : ℕ) : ZMod p) ≠ -1

theorem main : H1 → H2 → OMA.R_oeis_a239963_R2.H1 := by
  intro h1 h2 p r
  by_cases hle : p ≤ 300
  · exact h1 p r hle
  · exact h2 p r (by omega)

end OMA.R_oeis_a239963_R2_H1_R1
