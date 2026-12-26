import OMAReductions.R_oeis_a269304_R4_H2_R1

/-!
Split H1 interval 3 < p at p = 303.
-/

namespace OMA.R_oeis_a269304_R4_H2_R1_H1_R1

open OMA.S_oeis_a269304

def H1 : Prop :=
  ∀ p : ℕ, 3 < p → p ≤ 303 → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1

def H2 : Prop :=
  ∀ p : ℕ, 303 < p → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1

theorem main : H1 → H2 → OMA.R_oeis_a269304_R4_H2_R1.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 303
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a269304_R4_H2_R1_H1_R1
