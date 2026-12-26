import Mathlib

/-!
# Smooth manifolds as a full subcategory of the opposite of commutative algebras

Source: https://mathoverflow.net/questions/308214
Credit: @Kay0k1

The post asks for an account of differential geometry from the point of view of category theory, in particular of the relation
between geometric constructions and the categories in which they live.  main proves a basic theorem of this kind: the
contravariant functor which sends a manifold M to the ℝ-algebra C^∞(M) is fully faithful, for compact M as target of the maps.

* Fn I M is the algebra of smooth real functions on M.  Here M is modelled on the space E by the model with corners I, so
  manifolds with boundary are allowed.
* pullback F is the algebra homomorphism that sends f to f ∘ F.

M is compact and Hausdorff of finite dimension.  The manifold N is arbitrary in the second part, and is as M in the third.
-/

namespace OMA.S_mo_308214

open scoped Manifold ContDiff

/-- The algebra of smooth real functions on M. -/
abbrev Fn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] : Type :=
  ContMDiffMap I 𝓘(ℝ, ℝ) M ℝ ∞

/-- The homomorphism of algebras given by a smooth map. -/
noncomputable def pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
    (F : ContMDiffMap J I N M ∞) : Fn I M →ₐ[ℝ] Fn J N where
  toFun f := f.comp F
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M],
      -- the points of M are the homomorphisms from the algebra of functions to ℝ
      (∀ φ : Fn I M →ₐ[ℝ] ℝ, ∃! x : M, ∀ f, φ f = f x) ∧
      ∀ (E' : Type) [NormedAddCommGroup E'] [NormedSpace ℝ E'] (H' : Type) [TopologicalSpace H']
        (J : ModelWithCorners ℝ E' H') (N : Type) [TopologicalSpace N] [ChartedSpace H' N],
        -- smooth maps N ⟶ M are the same as homomorphisms of algebras in the other direction
        Function.Bijective (pullback : ContMDiffMap J I N M ∞ → (Fn I M →ₐ[ℝ] Fn J N)) ∧
        -- two compact manifolds are diffeomorphic if and only if their algebras are isomorphic
        (FiniteDimensional ℝ E' → IsManifold J ∞ N → T2Space N → CompactSpace N →
          (Nonempty (Diffeomorph I J M N ∞) ↔ Nonempty (Fn I M ≃ₐ[ℝ] Fn J N))) := by
  sorry

end OMA.S_mo_308214
