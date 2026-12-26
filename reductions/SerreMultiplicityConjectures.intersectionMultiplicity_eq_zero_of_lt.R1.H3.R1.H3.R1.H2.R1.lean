import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing for non-maximal primes: split by the dimension of the quotients

The step `H2` of `SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1`
asks for the vanishing of the intersection multiplicity of two prime quotients over a complete
ramified regular local ring when neither prime is the maximal ideal. It splits into two cases:

1. `H1`: one of the two quotients has dimension at most one. This is the curve case of the
   theorem of Roberts and of Gillet and Soule.
2. `H2`: both quotients have dimension at least two. This case is empty when `dim S` is at
   most four, because the two dimensions must sum to less than `dim S`.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1

open IsLocalRing
open scoped TensorProduct

/-- Ramified vanishing for non-maximal primes when one quotient has dimension at most one. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      P ≠ maximalIdeal S → Q ≠ maximalIdeal S →
      (ringKrullDim (S ⧸ P) ≤ 1 ∨ ringKrullDim (S ⧸ Q) ≤ 1) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Ramified vanishing for non-maximal primes when both quotients have dimension at least two. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      P ≠ maximalIdeal S → Q ≠ maximalIdeal S →
      1 < ringKrullDim (S ⧸ P) → 1 < ringKrullDim (S ⧸ Q) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hdim hP hQ
  rcases le_or_gt (ringKrullDim (S ⧸ P)) 1 with hp | hp
  · exact h1 S hchar P Q hfin hdim hP hQ (Or.inl hp)
  · rcases le_or_gt (ringKrullDim (S ⧸ Q)) 1 with hq | hq
    · exact h1 S hchar P Q hfin hdim hP hQ (Or.inr hq)
    · exact h2 S hchar P Q hfin hdim hP hQ hp hq

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1
