import OMAReductions.R_oeis_a309158_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a309158_R1_H1_R1

open OMA.S_oeis_a309158
open Nat

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3 ≤ p →
  (∀ d : ℕ, (2 ≤ d ∧ d ≤ p - 1 ∧ Even d) →
      (∃ r : ℕ, p ≤ r ∧ r+d ≤ (3*p) ∧ r.Prime ∧ (r+d).Prime))

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3 ≤ p →
  (∀ d : ℕ, (2 ≤ d ∧ d ≤ p - 1 ∧ Even d) →
      (∃ r : ℕ, p ≤ r ∧ r+d ≤ (3*p) ∧ r.Prime ∧ (r+d).Prime))

theorem main : H1 → H2 → OMA.R_oeis_a309158_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a309158_R1_H1_R1
