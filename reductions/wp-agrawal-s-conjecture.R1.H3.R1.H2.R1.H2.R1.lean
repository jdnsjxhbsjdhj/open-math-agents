import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → 7 ≤ q → p ≠ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ q - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ q - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime → 7 ≤ q → p ≠ q →
    Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ q - 1} : Set _))
        ((Polynomial.X - 1) ^ p) =
      Ideal.Quotient.mk (Ideal.span ({(Polynomial.X : Polynomial (ZMod (p ^ 2))) ^ q - 1} : Set _))
        (Polynomial.X ^ p - 1) →
    False

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R1_H2_R1_H2_R1
