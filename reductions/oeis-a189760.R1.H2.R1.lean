import OMAReductions.R_oeis_a189760_R1

/-!
Split H2 at r = 300.
-/

namespace OMA.R_oeis_a189760_R1_H2_R1

open OMA.S_oeis_a189760
open Nat Finset

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → 2^200 ≤ r → r.Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2*r ∧ (p*q-2).Prime

open Nat Finset

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → 2^200 ≤ r → r.Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2*r ∧ (p*q-2).Prime

open Nat Finset

theorem main : H1 → H2 → OMA.R_oeis_a189760_R1.H2 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_oeis_a189760_R1_H2_R1
