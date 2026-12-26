import OMAReductions.R_oeis_a257231_R1_H1_R1

/-!
Split H1 interval 1000003 ≤ p at p = 1001003.
-/

namespace OMA.R_oeis_a257231_R1_H1_R1_H1_R1

open OMA.S_oeis_a257231

def H1 : Prop :=
  ∀ p : ℕ, 1000003 ≤ p → p ≤ 1001003 → p.Prime →
    (∃ k : ℕ, p < k ^ 2 ∧ k ^ 2 < nextPrime p) →
    (0 < a p ∧ IsSquare (a p))

def H2 : Prop :=
  ∀ p : ℕ, 1001003 < p → p.Prime →
    (∃ k : ℕ, p < k ^ 2 ∧ k ^ 2 < nextPrime p) →
    (0 < a p ∧ IsSquare (a p))

theorem main : H1 → H2 → OMA.R_oeis_a257231_R1_H1_R1.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 1001003
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a257231_R1_H1_R1_H1_R1
