import OMAReductions.R_oeis_a370115_R2

/-!
Split H1 at d = 300.
-/

namespace OMA.R_oeis_a370115_R2_H1_R1

open OMA.S_oeis_a370115
open Finset

def H1 : Prop :=
  ∀ d p : ℕ, d ≤ 300 → 0 < d → p.Prime → p ∣ d →
    arithDeriv (Nat.lcm (p*p) (primExp d)) ≠ d

def H2 : Prop :=
  ∀ d p : ℕ, 300 < d → 0 < d → p.Prime → p ∣ d →
    arithDeriv (Nat.lcm (p*p) (primExp d)) ≠ d

theorem main : H1 → H2 → OMA.R_oeis_a370115_R2.H1 := by
  intro h1 h2 d p
  by_cases hle : d ≤ 300
  · exact h1 d p hle
  · exact h2 d p (by omega)

end OMA.R_oeis_a370115_R2_H1_R1
