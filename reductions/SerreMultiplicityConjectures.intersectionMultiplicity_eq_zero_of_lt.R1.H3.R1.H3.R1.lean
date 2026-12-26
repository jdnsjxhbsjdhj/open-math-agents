import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing for prime quotients: split by the maximal ideal

The step `H3` of `SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1`
asks for the vanishing of the intersection multiplicity of two prime quotients over a complete
ramified regular local ring of mixed characteristic. It splits into two cases:

1. `H1`: one of the two primes is the maximal ideal. Then the residue field is resolved by the
   Koszul complex on a regular system of parameters, and the multiplicity is a Koszul Euler
   characteristic of a module of dimension less than the number of parameters, so it is zero.
2. `H2`: neither prime is the maximal ideal. This is the core of the theorem of Roberts and of
   Gillet and Soule in the ramified case.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1

open IsLocalRing
open scoped TensorProduct

/-- Ramified vanishing for prime quotients when one prime is the maximal ideal. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      (P = maximalIdeal S ∨ Q = maximalIdeal S) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Ramified vanishing for prime quotients when neither prime is the maximal ideal. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) < ringKrullDim S →
      P ≠ maximalIdeal S → Q ≠ maximalIdeal S →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1.H3 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hdim
  by_cases hP : P = maximalIdeal S
  · exact h1 S hchar P Q hfin hdim (Or.inl hP)
  · by_cases hQ : Q = maximalIdeal S
    · exact h1 S hchar P Q hfin hdim (Or.inr hQ)
    · exact h2 S hchar P Q hfin hdim hP hQ

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1
