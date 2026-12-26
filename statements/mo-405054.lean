import Mathlib

/-!
# Multiplicative Automorphisms, Units of `ℤ[β, β⁻¹]`, and Yoneda Rigidity of Ring Objects

Source: https://mathoverflow.net/questions/405054
Where the claim lives: question body (lifting a multiplicative cohomology isomorphism
`h*_K(X) ≅ K*(X)` to an equivalence of ring spectra, motivating uniqueness of multiplicative
structures on complex periodic `K`-theory `KU_* ≅ ℤ[β, β⁻¹]`) and comment referencing
Brown representability for turning a morphism of multiplicative cohomology theories into a
map of homotopy ring spectra.

Formalized here (universe-polymorphic in `u`, `v`):
1. **Units of the Bott polynomial ring `KU_* = ℤ[β, β⁻¹]` (`LaurentPolynomial ℤ`):**
   Every unit `u : (LaurentPolynomial ℤ)ˣ` has the form `± T^k` for a unique `k : ℤ` (specifically,
   `u.val = LaurentPolynomial.C ε * LaurentPolynomial.T k` with `ε = 1 ∨ ε = -1`).
2. **Rigidity of ring automorphisms of `KU_*`:**
   Every ring automorphism `φ : LaurentPolynomial ℤ ≃+* LaurentPolynomial ℤ` sends `T` to
   `± T` or `± T⁻¹`, and is uniquely determined by `φ(T)` (in particular, if `φ(T) = T`, then
   `φ = RingEquiv.refl _`).
3. **Yoneda rigidity of ring-object structures (Brown representability core):**
   In any category `C` with binary products (`CategoryTheory.Limits.HasBinaryProducts C`) and a
   terminal object (`CategoryTheory.Limits.HasTerminal C`), define a commutative ring object
   structure `CommRingObj R` on `R : C` via morphisms `(add, mul : R ⨯ R ⟶ R)`, `(zero, one : ⊤_ C ⟶ R)`,
   and `(neg : R ⟶ R)` making `Hom(X, R)` a `CommRing` naturally in `X`. We prove:
   - Any natural isomorphism `α : (yoneda.obj R₁) ≅ (yoneda.obj R₂)` that preserves the
     `CommRing` operations on `Hom(X, R_i)` for every `X : C` is induced by a **unique**
     isomorphism `e : R₁ ≅ R₂` preserving `add, mul, zero, one, neg`.
   - In particular, two `CommRingObj` structures on the same object `R` inducing the same
     `CommRing` structure on `Hom(X, R)` for all `X` are strictly equal.

What is not stated: `S`-algebras, `E_∞`-ring spectra, Brown representability itself,
`Γ`-cohomology, or the Baker–Richter theorem on uniqueness of the `E_∞`-structure on `KU`.

Credit: @yhay81
-/

namespace OMA.S_mo_405054

open CategoryTheory CategoryTheory.Limits

universe v u

/-- A commutative ring object in a category `C` with finite products, specified by its
structure morphisms and the condition that they make `Hom(X, R)` a `CommRing` for all `X`. -/
structure CommRingObj (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasTerminal C]
    (R : C) where
  add : R ⨯ R ⟶ R
  mul : R ⨯ R ⟶ R
  neg : R ⟶ R
  zero : ⊤_ C ⟶ R
  one : ⊤_ C ⟶ R
  add_assoc : ∀ {X : C} (a b c : X ⟶ R),
    prod.lift (prod.lift a b ≫ add) c ≫ add = prod.lift a (prod.lift b c ≫ add) ≫ add
  zero_add : ∀ {X : C} (a : X ⟶ R),
    prod.lift (terminal.from X ≫ zero) a ≫ add = a
  add_zero : ∀ {X : C} (a : X ⟶ R),
    prod.lift a (terminal.from X ≫ zero) ≫ add = a
  add_comm : ∀ {X : C} (a b : X ⟶ R),
    prod.lift a b ≫ add = prod.lift b a ≫ add
  neg_add : ∀ {X : C} (a : X ⟶ R),
    prod.lift (a ≫ neg) a ≫ add = terminal.from X ≫ zero
  mul_assoc : ∀ {X : C} (a b c : X ⟶ R),
    prod.lift (prod.lift a b ≫ mul) c ≫ mul = prod.lift a (prod.lift b c ≫ mul) ≫ mul
  one_mul : ∀ {X : C} (a : X ⟶ R),
    prod.lift (terminal.from X ≫ one) a ≫ mul = a
  mul_one : ∀ {X : C} (a : X ⟶ R),
    prod.lift a (terminal.from X ≫ one) ≫ mul = a
  mul_comm : ∀ {X : C} (a b : X ⟶ R),
    prod.lift a b ≫ mul = prod.lift b a ≫ mul
  left_distrib : ∀ {X : C} (a b c : X ⟶ R),
    prod.lift a (prod.lift b c ≫ add) ≫ mul =
      prod.lift (prod.lift a b ≫ mul) (prod.lift a c ≫ mul) ≫ add

/-- A morphism of commutative ring objects in `C`. -/
def IsCommRingObjHom {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasTerminal C]
    {R₁ R₂ : C} (S₁ : CommRingObj C R₁) (S₂ : CommRingObj C R₂) (f : R₁ ⟶ R₂) : Prop :=
  S₁.add ≫ f = prod.map f f ≫ S₂.add ∧
  S₁.mul ≫ f = prod.map f f ≫ S₂.mul ∧
  S₁.neg ≫ f = f ≫ S₂.neg ∧
  S₁.zero ≫ f = S₂.zero ∧
  S₁.one ≫ f = S₂.one

theorem main : (∀ u : (LaurentPolynomial ℤ)ˣ, ∃ (ε : ℤ) (k : ℤ), (ε = 1 ∨ ε = -1) ∧ u.val = LaurentPolynomial.C ε * LaurentPolynomial.T k ∧ ∀ (ε' k' : ℤ), (ε' = 1 ∨ ε' = -1) → u.val = LaurentPolynomial.C ε' * LaurentPolynomial.T k' → ε' = ε ∧ k' = k) ∧ (∀ φ : LaurentPolynomial ℤ ≃+* LaurentPolynomial ℤ, (∃ (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ (φ (LaurentPolynomial.T 1) = LaurentPolynomial.C ε * LaurentPolynomial.T 1 ∨ φ (LaurentPolynomial.T 1) = LaurentPolynomial.C ε * LaurentPolynomial.T (-1))) ∧ (φ (LaurentPolynomial.T 1) = LaurentPolynomial.T 1 → φ = RingEquiv.refl (LaurentPolynomial ℤ))) ∧ (∀ (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasTerminal C] (R₁ R₂ : C) (S₁ : CommRingObj C R₁) (S₂ : CommRingObj C R₂) (α : yoneda.obj R₁ ≅ yoneda.obj R₂), (∀ (X : C) (a b : X ⟶ R₁), α.hom.app (Opposite.op X) (prod.lift a b ≫ S₁.add) = prod.lift (α.hom.app (Opposite.op X) a) (α.hom.app (Opposite.op X) b) ≫ S₂.add) → (∀ (X : C) (a b : X ⟶ R₁), α.hom.app (Opposite.op X) (prod.lift a b ≫ S₁.mul) = prod.lift (α.hom.app (Opposite.op X) a) (α.hom.app (Opposite.op X) b) ≫ S₂.mul) → (∀ (X : C) (a : X ⟶ R₁), α.hom.app (Opposite.op X) (a ≫ S₁.neg) = (α.hom.app (Opposite.op X) a) ≫ S₂.neg) → (∀ (X : C), α.hom.app (Opposite.op X) (terminal.from X ≫ S₁.zero) = terminal.from X ≫ S₂.zero) → (∀ (X : C), α.hom.app (Opposite.op X) (terminal.from X ≫ S₁.one) = terminal.from X ≫ S₂.one) → ∃! (e : R₁ ≅ R₂), IsCommRingObjHom S₁ S₂ e.hom ∧ IsCommRingObjHom S₂ S₁ e.inv ∧ (∀ (X : C) (a : X ⟶ R₁), α.hom.app (Opposite.op X) a = a ≫ e.hom)) ∧ (∀ (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasTerminal C] (R : C) (S₁ S₂ : CommRingObj C R), (∀ {X : C} (a b : X ⟶ R), prod.lift a b ≫ S₁.add = prod.lift a b ≫ S₂.add) → (∀ {X : C} (a b : X ⟶ R), prod.lift a b ≫ S₁.mul = prod.lift a b ≫ S₂.mul) → (∀ {X : C} (a : X ⟶ R), a ≫ S₁.neg = a ≫ S₂.neg) → S₁.zero = S₂.zero → S₁.one = S₂.one → S₁ = S₂) := by sorry

end OMA.S_mo_405054
