import Mathlib

/-!
# The Tate conjecture and the summands of the decomposition theorem

Source: https://mathoverflow.net/questions/482910

The post asks whether the Tate conjecture for a singular projective variety X can be stated with intersection cohomology.
Take a resolution of X. By the decomposition theorem its cohomology V (in the relevant degree, Tate twisted) splits into
summands cut out by projectors that commute with the Galois group G; one summand is the intersection cohomology of X, the
others are intersection cohomology of smaller strata. Let A in V be the span of the algebraic classes. The Tate conjecture
for V says that the G-invariant vectors of V are exactly A. If the projectors preserve A (they are given by algebraic
correspondences), the following linear algebra applies.

`main` states, for a field K, a representation ρ of a group G on a K-vector space V, a finite family of projectors π i
with sum the identity that commute with ρ and map A into A: the Tate statement for V holds if and only if, for every i,
the G-invariant vectors in the image of π i are exactly the image of A under π i.
-/

namespace OMA.S_mo_482910

theorem main :
    ∀ (K V G : Type) [Field K] [AddCommGroup V] [Module K V] [Group G] (ρ : Representation K G V)
      (ι : Type) [Fintype ι] (π : ι → (V →ₗ[K] V)) (A : Submodule K V),
      (∀ i, π i ∘ₗ π i = π i) → (∑ i, π i = LinearMap.id) →
      (∀ i g, π i ∘ₗ ρ g = ρ g ∘ₗ π i) → (∀ i, A.map (π i) ≤ A) →
      ((∀ v : V, (∀ g, ρ g v = v) ↔ v ∈ A) ↔
        ∀ i, ∀ w ∈ LinearMap.range (π i), ((∀ g, ρ g w = w) ↔ w ∈ A.map (π i))) := by
  sorry

end OMA.S_mo_482910
