import OMAReductions.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ p j : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → 4 ≤ j →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (2 ^ j) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (2 ^ j) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

def H2 : Prop :=
  ∀ p j : ℕ, 300 < p → p.Prime → p ≠ 2 → 4 ≤ j →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (2 ^ j) - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ (2 ^ j) - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 p j
  by_cases hle : p ≤ 300
  · exact h1 p j hle
  · exact h2 p j (by omega)

end OMA.R_wp_agrawal_s_conjecture_R1_H4_R1_H1_R1_H1_R1
