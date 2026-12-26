import OMAReductions.R_oeis_a282322_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a282322_R1_H2_R1_H2_R1

open OMA.S_oeis_a282322
open OMA.S_oeis_a282322

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 7 < p → p % 3 = 1 → p % 5 = 3 →
    ¬ (p-2).Prime → 97 < (p-2).minFac →
    ¬ ((p-2)/(p-2).minFac).Prime → p ∈ Set.range a135508

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 7 < p → p % 3 = 1 → p % 5 = 3 →
    ¬ (p-2).Prime → 97 < (p-2).minFac →
    ¬ ((p-2)/(p-2).minFac).Prime → p ∈ Set.range a135508

theorem main : H1 → H2 → OMA.R_oeis_a282322_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a282322_R1_H2_R1_H2_R1
