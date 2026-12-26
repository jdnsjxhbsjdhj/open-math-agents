import Mathlib

/-!
# Endomorphism Splitting of Product Abelian Surfaces `E₁ × E₂` and Translation Rigidity

Source: https://mathoverflow.net/questions/319971 (question body on the
isomorphism problem for abelian surfaces, specifically comparing Jacobians of
genus-`2` curves with products `E₁ × E₂` of two elliptic curves).

This statement formalizes two exact algebraic pillars distinguishing product
abelian surfaces `A = E₁ × E₂` from simple abelian surfaces:
1. **Endomorphism ring splitting:** for any commutative ring `R` and
   `R`-modules `E₁, E₂` (modeling `Hom(E_i, E_j)`), there is a canonical
   splitting of `Module.End R (E₁ × E₂)`: whenever `∀ φ : E₁ →ₗ[R] E₂, φ = 0`
   and `∀ ψ : E₂ →ₗ[R] E₁, ψ = 0` (the non-isogenous case `Hom(E₁, E₂) = 0`),
   we have a ring isomorphism
   `Module.End R (E₁ × E₂) ≃+* Module.End R E₁ × Module.End R E₂`!
2. **Idempotent decomposition of a product:** for any additive groups `E₁, E₂`,
   the projection `e : E₁ × E₂ →+ E₁ × E₂`, `(x, y) ↦ (x, 0)`, is a nontrivial
   idempotent (`e.comp e = e`, and `e ≠ 0`, `e ≠ id` whenever `E₁, E₂` are
   nontrivial) whose range is isomorphic to `E₁` and kernel is isomorphic to `E₂`.
3. **Rigidity up to translation:** for any additive groups `A, B` and maps
   `f : A → B` of the form `f x = φ x + c` (`φ : A →+ B`, `c : B`), both the
   homomorphism `φ` and the translation vector `c` are uniquely determined by
   `f` (`c = f 0`, `φ x = f x - f 0`).

What is not formalized: decidability of the isomorphism problem for abelian
surfaces over number fields or Torelli criteria for genus-`2` Jacobians.

Credit: @yhay81
-/

namespace OMA.S_mo_319971

theorem main : (∀ (R E₁ E₂ : Type) [CommRing R] [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂], (∀ φ : E₁ →ₗ[R] E₂, φ = 0) → (∀ ψ : E₂ →ₗ[R] E₁, ψ = 0) → Nonempty (Module.End R (E₁ × E₂) ≃+* Module.End R E₁ × Module.End R E₂)) ∧ (∀ (E₁ E₂ : Type) [AddCommGroup E₁] [AddCommGroup E₂], let e : E₁ × E₂ →+ E₁ × E₂ := { toFun := fun p ↦ (p.1, 0), map_zero' := rfl, map_add' := fun _ _ ↦ by simp }; e.comp e = e ∧ Nonempty (e.range ≃+ E₁) ∧ Nonempty (e.ker ≃+ E₂)) ∧ (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (φ₁ φ₂ : A →+ B) (c₁ c₂ : B), (∀ x : A, φ₁ x + c₁ = φ₂ x + c₂) → φ₁ = φ₂ ∧ c₁ = c₂) := by sorry

end OMA.S_mo_319971
