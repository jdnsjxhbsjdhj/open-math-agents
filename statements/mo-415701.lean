import Mathlib

/- The characteristic class of the structure sheaf as a D module. The Spencer resolution of O has terms D tensor the k th exterior power of the tangent bundle, so under the identification of K theory of D modules with K theory of coherent sheaves its class is the alternating sum of these exterior powers, and its Chern character times the Todd class of X is computed by Chern roots x i. The ring R stands for the rational cohomology of a splitting space: a class of degree above d vanishes, which is expressed by saying that the roots are nilpotent and the product of all roots times any root is zero. The theorem says that the result is the Euler class up to the sign (-1) to the d. -/
namespace OMA.S_mo_415701

open IsNilpotent

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The power series (1 - exp(-x)) / x, truncated at the nilpotency order of x. -/
noncomputable def toddDen (x : R) : R :=
  ∑ k ∈ Finset.range (nilpotencyClass x), ((k + 1).factorial : ℚ)⁻¹ • (-x) ^ k

/-- The Todd class of a line bundle with first Chern class x. -/
noncomputable def toddRoot (x : R) : R := Ring.inverse (toddDen x)

theorem main :
    ∀ (R : Type) [CommRing R] [Algebra ℚ R] (d : ℕ) (x : Fin d → R),
      (∀ i, IsNilpotent (x i)) → (∀ j, (∏ i, x i) * x j = 0) →
      (∀ i, toddRoot (x i) * (1 - exp (-x i)) = x i) ∧
      (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, (-1 : R) ^ S.card * ∏ i ∈ S, exp (x i))
          * ∏ i, toddRoot (x i) = (-1) ^ d * ∏ i, x i ∧
      (∀ (r : ℕ), (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
          (-1 : R) ^ S.card * ((r : R) * ∏ i ∈ S, exp (x i))) * ∏ i, toddRoot (x i)
            = (r : R) * ((-1) ^ d * ∏ i, x i)) := by
  sorry

end OMA.S_mo_415701
