import Mathlib

/-!
# The weight one Gersten complex of a one-dimensional local domain detects singularity, and its homology need not be rational

Source: https://mathoverflow.net/questions/290227

The post asks which aspects of a singularity are detected by the failure of exactness of the Gersten complex of a local
scheme, whether there are conditions on a singularity which still imply exactness, and suggests that the homology for
singular local schemes essentially of finite type over a field should consist of rational vector spaces.

Let A be a one-dimensional Noetherian local domain with fraction field K. The Gersten complex for K_1 (Quillen or Milnor
K-theory), augmented by K_1(A), is
  0 -> A^* -> K^* -> Z -> 0,
where the residue map sends a/b to length(A/a) - length(A/b). In Mathlib this map is Ring.ordFrac, with values written
multiplicatively in the integers with a zero added; WithZero.exp n is the integer n.

1. If the residue field is infinite, the complex is exact at K^* if and only if A is a discrete valuation ring, that is, if
   and only if A is regular. If A is regular the complex is exact everywhere. So in dimension one no singularity, not even a
   unibranch one such as a cusp (whose resolution has a contractible dual complex), has an exact Gersten complex.
2. There is a one-dimensional local domain A, essentially of finite type over the field of real numbers, for which the image
   of K^* -> Z is exactly the even integers. So the homology of its Gersten complex at the closed point is Z/2, which is not a
   rational vector space, and the complex with coefficients mod 2 is not exact either. The ring is the local ring of the
   plane curve u^2 + v^2 = 0 at the origin.
-/

namespace OMA.S_mo_290227

universe u v

/-- The Gersten complex A^* -> K^* -> Z is exact in the middle: every element of K^* of order zero is a unit of A. -/
def ExactAtFunctionField (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K] : Prop :=
  ∀ x : K, x ≠ 0 → Ring.ordFrac A x = WithZero.exp (0 : ℤ) → ∃ w : Aˣ, algebraMap A K w = x

/-- The integer n is in the image of the residue map K^* -> Z. -/
def InImage (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K] (n : ℤ) : Prop :=
  ∃ x : K, x ≠ 0 ∧ Ring.ordFrac A x = WithZero.exp n

theorem main :
    (∀ (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsLocalRing A]
        (K : Type v) [Field K] [Algebra A K] [IsFractionRing A K], ¬ IsField A →
      (IsDiscreteValuationRing A → ExactAtFunctionField A K ∧ ∀ n, InImage A K n) ∧
      (Infinite (IsLocalRing.ResidueField A) → ExactAtFunctionField A K → IsDiscreteValuationRing A)) ∧
    (∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsNoetherianRing A) (_ : Ring.KrullDimLE 1 A)
        (_ : IsLocalRing A) (_ : Algebra ℝ A) (K : Type) (_ : Field K) (_ : Algebra A K) (_ : IsFractionRing A K),
      ¬ IsField A ∧ Algebra.EssFiniteType ℝ A ∧ ∀ n : ℤ, InImage A K n ↔ Even n) := by
  sorry

end OMA.S_mo_290227
