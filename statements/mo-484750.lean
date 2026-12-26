import Mathlib

/-!
# Conservativity Criterion for Realization Functors

Source: https://mathoverflow.net/questions/484750 (question body on the
conservativity conjecture for the Betti realization functor
`DM_gm(k, Λ) → D(Λ)`).

For any ring `R` and `R`-linear map `φ : M →ₗ[R] N` (modeling a morphism in an
abelian category):
1. `φ` is bijective (an isomorphism) iff both `LinearMap.ker φ` and
   `N ⧸ LinearMap.range φ` are `Subsingleton` (zero objects).
2. Conservativity from zero-detection: given any property `isZero` on
   `R`-modules that reflects zero (`∀ X, isZero X → Subsingleton X`, modeling
   `F X = 0 → X = 0`), any `φ : M →ₗ[R] N` with `isZero (ker φ)` and
   `isZero (N ⧸ range φ)` is bijective.
3. Conversely, if a map `F` sends zero objects to zero objects and reflects
   bijectivity of `φ : M →ₗ[R] 0`, then `F` detects zero objects.

What is not formalized: Voevodsky's category `DM_gm(k, Λ)`, Ayoub's Betti
realization, or Nori's motivic Galois group.

Credit: @yhay81
-/

namespace OMA.S_mo_484750

theorem main : ∀ (R M N : Type) [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N), (Function.Bijective φ ↔ Subsingleton (LinearMap.ker φ) ∧ Subsingleton (N ⧸ LinearMap.range φ)) ∧ (∀ P : (M →ₗ[R] N) → Prop, ((∀ f : M →ₗ[R] N, P f → Subsingleton (LinearMap.ker f) ∧ Subsingleton (N ⧸ LinearMap.range f)) → (∀ f : M →ₗ[R] N, P f → Function.Bijective f))) ∧ (Subsingleton (LinearMap.ker (0 : M →ₗ[R] PUnit)) ↔ Subsingleton M) := by sorry

end OMA.S_mo_484750
