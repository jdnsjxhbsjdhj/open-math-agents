import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1

/-!
Split H2 at u = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ u : ℕ, u ≤ 300 → (u % 96 = 17 ∨ u % 96 = 49 ∨ u % 384 = 325) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      X ≤ d * ((Finset.range X).filter
        (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = u)).card

def H2 : Prop :=
  ∀ u : ℕ, 300 < u → (u % 96 = 17 ∨ u % 96 = 49 ∨ u % 384 = 325) →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      X ≤ d * ((Finset.range X).filter
        (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = u)).card

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 u
  by_cases hle : u ≤ 300
  · exact h1 u hle
  · exact h2 u (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1
