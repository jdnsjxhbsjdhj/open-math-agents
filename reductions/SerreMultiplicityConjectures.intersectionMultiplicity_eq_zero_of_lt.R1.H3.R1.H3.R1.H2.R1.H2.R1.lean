import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Ramified Serre vanishing for primes with quotients of dimension at least two: split by the gap

The step `H2` of
`SerreMultiplicityConjectures.intersectionMultiplicity_eq_zero_of_lt.R1.H3.R1.H3.R1.H2.R1`
asks for the vanishing of the intersection multiplicity of two prime quotients over a complete
ramified regular local ring, when neither prime is the maximal ideal and both quotients have
dimension at least two. Such a case needs `dim S` at least five. Write the gap as
`dim S - (dim (S ⧸ P) + dim (S ⧸ Q))`, which is at least one. The step splits by the gap:

1. `H1`: the gap is exactly one.
2. `H2`: the gap is at least two.
-/

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1

open IsLocalRing
open scoped TensorProduct

/-- Ramified vanishing, both quotients of dimension at least two, gap exactly one. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) + 1 = ringKrullDim S →
      P ≠ maximalIdeal S → Q ≠ maximalIdeal S →
      1 < ringKrullDim (S ⧸ P) → 1 < ringKrullDim (S ⧸ Q) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

/-- Ramified vanishing, both quotients of dimension at least two, gap at least two. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S],
    (ringChar (ResidueField S) : S) ≠ 0 ∧ (ringChar (ResidueField S) : S) ∈ maximalIdeal S ^ 2 →
    ∀ (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
      IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
      ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) + 1 < ringKrullDim S →
      P ≠ maximalIdeal S → Q ≠ maximalIdeal S →
      1 < ringKrullDim (S ⧸ P) → 1 < ringKrullDim (S ⧸ Q) →
      Module.intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = 0

theorem main : H1 → H2 →
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 S _ _ _ hchar P Q _ _ hfin hdim hP hQ hp hq
  obtain ⟨rp, hrp⟩ :=
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1.quotient_dimension_nat
      P ‹P.IsPrime›.ne_top
  obtain ⟨rq, hrq⟩ :=
    OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1.quotient_dimension_nat
      Q ‹Q.IsPrime›.ne_top
  have hd : (((maximalIdeal S).spanFinrank : ℕ) : WithBot ℕ∞) = ringKrullDim S :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hlt : rp + rq < (maximalIdeal S).spanFinrank := by
    rw [hrp, hrq, ← hd] at hdim
    exact_mod_cast hdim
  rcases Nat.lt_or_ge (rp + rq + 1) (maximalIdeal S).spanFinrank with h | h
  · refine h2 S hchar P Q hfin ?_ hP hQ hp hq
    rw [hrp, hrq, ← hd]
    exact_mod_cast h
  · refine h1 S hchar P Q hfin ?_ hP hQ hp hq
    rw [hrp, hrq, ← hd]
    have he : rp + rq + 1 = (maximalIdeal S).spanFinrank := by omega
    exact_mod_cast he

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_eq_zero_of_lt_R1_H3_R1_H3_R1_H2_R1_H2_R1
