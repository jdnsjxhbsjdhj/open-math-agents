import Mathlib

/-!
# Positivity and semisimplicity for realizations of pure motives

Source: https://mathoverflow.net/questions/44938
Credit: @Kay0k1

Polarizable pure Hodge structures form a semisimple category.  The post asks whether a similar result
for etale cohomology fails to follow because positivity of the bilinear forms is not available, and
whether in characteristic `0` it can be proved by comparison with singular cohomology.

A realization is modelled by a finite dimensional vector space with operators `S g`, `g ∈ G`; the
subobjects are the invariant subspaces, and `Semisimple S` says that each of them has an invariant
complement.

(1) Positivity gives semisimplicity.  Let `B` be a reflexive form on `V` over `K` with
    `B(gx, gy) = χ(g) B(x, y)`, `χ` a character (the Tate twist).  Assume that over some extension
    field `L` there is an operator `C` (the Weil operator, `K = ℚ`, `L = ℝ`) that preserves each
    subspace `L ⊗ W`, `W` invariant, and that `B(x, C x) ≠ 0` for all `x ≠ 0` in `V`.
    Then `V` is semisimple.
(2) Without positivity the argument fails over every field, for example `K = ℚ_ℓ`.  For each group `G`
    with a nonzero homomorphism `a` to the additive group of `K` there is a representation on
    `K⁴`, given by matrices with entries `0`, `1`, `±a(g)`, that has a nondegenerate invariant form, which
    can be chosen symmetric or alternating, and that is not semisimple.  An example for `G` is the
    Galois group of a number field with a homomorphism onto `ℤ_ℓ`.
(3) Comparison: if `G` acts on a vector space over `ℚ` and preserves a positive definite symmetric
    form, then the action on `K ⊗ V` is semisimple for each field `K` of characteristic `0`, for example
    `K = ℚ_ℓ`.

So the answer to the first question is yes in this sense: the forms on etale cohomology are nondegenerate,
and this alone does not imply semisimplicity.  The comparison helps for groups that act on the
rational singular cohomology and preserve a positive form there.  The Galois group is not known to do so
and (3) does not apply to it directly.

Caveats: motives, Hodge structures and etale cohomology are not formalized; the theorem is about the
linear algebra.  It does not say that the etale cohomology of a smooth projective variety is not
semisimple, which is expected to be semisimple.  Mixed realizations are not treated.
-/

namespace OMA.S_mo_44938

open TensorProduct

/-- Each subspace invariant under all operators `S g` has an invariant complement. -/
def Semisimple {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] (S : G → V →ₗ[K] V) : Prop :=
  ∀ W : Submodule K V, (∀ g, ∀ x ∈ W, S g x ∈ W) →
    ∃ W' : Submodule K V, (∀ g, ∀ x ∈ W', S g x ∈ W') ∧ IsCompl W W'

theorem main :
    -- (1) positivity with respect to a Weil operator
    (∀ (K L V G : Type) [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] [Group G] (ρ : G →* Module.End K V) (χ : G → K)
      (B : LinearMap.BilinForm K V) (C : (L ⊗[K] V) →ₗ[L] (L ⊗[K] V)),
      B.IsRefl → (∀ g x y, B (ρ g x) (ρ g y) = χ g * B x y) →
      (∀ W : Submodule K V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) →
        ∀ z ∈ W.baseChange L, C z ∈ W.baseChange L) →
      (∀ x : V, x ≠ 0 → B.baseChange L (1 ⊗ₜ x) (C (1 ⊗ₜ x)) ≠ 0) →
      Semisimple fun g => ρ g) ∧
    -- (2) nondegenerate invariant forms are not sufficient
    (∀ (K G : Type) [Field K] [Group G] (a : G →* Multiplicative K), (∃ g, a g ≠ 1) →
      ∀ ε : K, ε = 1 ∨ ε = -1 →
      ∃ (ρ : G →* Module.End K (Fin 4 → K)) (B : LinearMap.BilinForm K (Fin 4 → K)),
        (∀ g x, ρ g x = ![x 0 + (a g).toAdd * x 1, x 1, x 2, x 3 - (a g).toAdd * x 2]) ∧
        B.Nondegenerate ∧ (∀ x y, B y x = ε * B x y) ∧ (ε = -1 → B.IsAlt) ∧
        (∀ g x y, B (ρ g x) (ρ g y) = B x y) ∧ ¬ Semisimple fun g => ρ g) ∧
    -- (3) comparison with a positive definite rational structure
    (∀ (V G K : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Group G]
      [Field K] [Algebra ℚ K] (ρ : G →* Module.End ℚ V) (B : LinearMap.BilinForm ℚ V),
      (∀ x y, B x y = B y x) → (∀ x, x ≠ 0 → 0 < B x x) →
      (∀ g x y, B (ρ g x) (ρ g y) = B x y) →
      Semisimple fun g => (ρ g).baseChange K) := by
  sorry

end OMA.S_mo_44938
