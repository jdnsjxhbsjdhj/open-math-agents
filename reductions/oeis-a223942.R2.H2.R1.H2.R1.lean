import OMAReductions.R_oeis_a223942_R2_H2_R1

/-!
Split tail 2791 < p at p = 3091.
-/

namespace OMA.R_oeis_a223942_R2_H2_R1_H2_R1

open PrimeGeneratorShapes

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2791 < p → p ≤ 3091 → ¬ (p/2).Prime → p%4=3 → ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p)=p-1 ∧ q^2≤7*p

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3091 < p → ¬ (p/2).Prime → p%4=3 → ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p)=p-1 ∧ q^2≤7*p

theorem main : H1 → H2 → OMA.R_oeis_a223942_R2_H2_R1.H2 := by
  intro h1 h2 p hp hp1 hnp h4
  by_cases hle : p ≤ 3091
  · exact h1 p hp hp1 hle hnp h4
  · exact h2 p hp (by omega) hnp h4

end OMA.R_oeis_a223942_R2_H2_R1_H2_R1
