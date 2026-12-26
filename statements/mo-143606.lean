import Mathlib

/-!
# Splitting of the Thom–Gysin Sequence for Non-Zero-Divisor Euler Classes

Source: https://mathoverflow.net/questions/143606 (question body recalling
that when the `T`-equivariant Euler class is not a zero-divisor, the
Thom–Gysin sequence splits into short exact sequences).

1. Long-exact splitting: in an exact sequence of `R`-modules
   `A →[α] B →[β] C →[δ] A' →[α'] B'`, if `α'` is injective, then `δ = 0`,
   `β` is surjective, and `LinearMap.range α = LinearMap.ker β` (so
   `A → B → C → 0` is short exact; if also `α` is injective, it is a full
   short exact sequence `0 → A → B → C → 0`).
2. Non-zero-divisor Euler class: in a commutative ring `R`, an element `e : R`
   satisfies `∀ x : R, e * x = 0 → x = 0` iff multiplication `fun x ↦ e * x` is
   injective, in which case `R →[e·] R → R ⧸ Ideal.span {e} → 0` is a short
   exact sequence.

What is not formalized: equivariant cohomology `H_T^*(X; ℚ)` of singular
affine varieties or normal cones of smooth strata.

Credit: @yhay81
-/

namespace OMA.S_mo_143606

theorem main : (∀ (R A B C A' B' : Type) [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] (α : A →ₗ[R] B) (β : B →ₗ[R] C) (δ : C →ₗ[R] A') (α' : A' →ₗ[R] B'), LinearMap.range α = LinearMap.ker β → LinearMap.range β = LinearMap.ker δ → LinearMap.range δ = LinearMap.ker α' → Function.Injective α' → δ = 0 ∧ Function.Surjective β ∧ LinearMap.range α = LinearMap.ker β) ∧ (∀ (R : Type) [CommRing R] (e : R), let mulE : R →ₗ[R] R := LinearMap.mulLeft R e; Function.Injective mulE ↔ (∀ x : R, e * x = 0 → x = 0)) ∧ (∀ (R : Type) [CommRing R] (e : R), let mulE : R →ₗ[R] R := LinearMap.mulLeft R e; LinearMap.range mulE = Ideal.span {e} ∧ Function.Surjective (Ideal.span {e}).mkQ ∧ LinearMap.range mulE = LinearMap.ker (Ideal.span {e}).mkQ) := by sorry

end OMA.S_mo_143606
