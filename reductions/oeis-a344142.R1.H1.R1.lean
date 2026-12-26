import OMAReductions.R_oeis_a344142_R1

/-!
Split H1 interval 8 ≤ n at n = 308.
-/

namespace OMA.R_oeis_a344142_R1_H1_R1

open OMA.S_oeis_a344142
open Polynomial
open scoped Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 308 → Even n →
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → Even n →
    ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p

theorem main : H1 → H2 → OMA.R_oeis_a344142_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 308
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a344142_R1_H1_R1
