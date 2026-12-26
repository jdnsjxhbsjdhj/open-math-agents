import OMAReductions.R_oeis_a236108_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a236108_R1_H1_R1

open OMA.S_oeis_a236108

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime →
    ¬ (IsPartNum p ∧ IsPartNum q ∧ IsPartNum (p * p) ∧ IsPartNum (p * q))

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime →
    ¬ (IsPartNum p ∧ IsPartNum q ∧ IsPartNum (p * p) ∧ IsPartNum (p * q))

theorem main : H1 → H2 → OMA.R_oeis_a236108_R1.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a236108_R1_H1_R1
