import Mathlib

/-!
# MathOverflow 268167: Exponentials of profunctors

Source: https://mathoverflow.net/questions/268167

Suppose `f : B → A` is an exponentiable functor between small categories, so that pullback
`f* : Cat/A → Cat/B` has a right adjoint `Π_f : Cat/B → Cat/A`. Then `f × 2` and `f × 3` are
also exponentiable, and identifying categories over `B × 2` with profunctors over `B` and
categories over `B × 3` with pairs of profunctors equipped with a composition map, `Π_f` extends
to a normal lax double functor `Prof/B → Prof/A`. The question asks under what conditions on `f`
this normal lax double functor is strong (i.e., preserves composites of profunctors up to
isomorphism), and remarks that it could even be always strong.

We formalize the exact necessary and sufficient characterization (`StrongCond f`), together with
the fact that `Π_f` is not always strong:
1. Every fiber `f⁻¹(a)` is finite and discrete.
2. Every non-identity morphism `α : a₀ → a₁` in `A` with at least one lift in `B` has a unique
   lift, and both fibers `f⁻¹(a₀)` and `f⁻¹(a₁)` are singletons.
3. For every morphism `α : a₀ → a₁` in `A` with no lift in `B`, the category of factorizations
   `α = α₁ ≫ α₂` through objects `a'` with empty fiber `f⁻¹(a') = ∅` is nonempty and connected.

Conventions:
- Small categories are objects of `Cat.{0, 0}`, categories over `B` are objects of `Over B`, and
  exponentiability is `(Over.pullback f).IsLeftAdjoint`.
- The ordinal category `3` is `Fin 3` with its preorder category structure. A category `E` over
  `B × 3` is a composite of its `{0, 1}` and `{1, 2}` profunctor fibers over its `{1}` fiber iff
  the square of full-subcategory inclusions `E₁ → E₀₁, E₁₂ → E` is a pushout in `Cat.{0, 0}`.
-/

namespace OMA.S_mo_268167

open CategoryTheory

/-- The product morphism `f × id₃ : B × Fin 3 ⟶ A × Fin 3` in `Cat.{0, 0}`. -/
def prodFin3 {B A : Cat.{0, 0}} (f : B ⟶ A) :
    Cat.of (↑B × Fin 3) ⟶ Cat.of (↑A × Fin 3) :=
  (f.toFunctor.prod (𝟭 (Fin 3))).toCatHom

/-- The `{0, 1}` fiber predicate of a category over `B × Fin 3`. -/
def prop01 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) : ObjectProperty ↑E.left :=
  fun x => (E.hom.toFunctor.obj x).2 ≤ 1

/-- The `{1, 2}` fiber predicate of a category over `B × Fin 3`. -/
def prop12 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) : ObjectProperty ↑E.left :=
  fun x => 1 ≤ (E.hom.toFunctor.obj x).2

/-- The `{1}` fiber predicate of a category over `B × Fin 3`. -/
def prop1 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) : ObjectProperty ↑E.left :=
  fun x => (E.hom.toFunctor.obj x).2 = 1

/-- Inclusion of the `{1}` fiber into the `{0, 1}` fiber. -/
def inc1_01 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) :
    Cat.of (prop1 E).FullSubcategory ⟶ Cat.of (prop01 E).FullSubcategory :=
  (ObjectProperty.ιOfLE (fun _ h => le_of_eq h)).toCatHom

/-- Inclusion of the `{1}` fiber into the `{1, 2}` fiber. -/
def inc1_12 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) :
    Cat.of (prop1 E).FullSubcategory ⟶ Cat.of (prop12 E).FullSubcategory :=
  (ObjectProperty.ιOfLE (fun _ h => ge_of_eq h)).toCatHom

/-- Inclusion of the `{0, 1}` fiber into `E.left`. -/
def inc01 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) :
    Cat.of (prop01 E).FullSubcategory ⟶ E.left :=
  (prop01 E).ι.toCatHom

/-- Inclusion of the `{1, 2}` fiber into `E.left`. -/
def inc12 {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) :
    Cat.of (prop12 E).FullSubcategory ⟶ E.left :=
  (prop12 E).ι.toCatHom

/-- `E` over `B × Fin 3` exhibits its `{0, 2}` profunctor as the composite of its `{0, 1}` and
`{1, 2}` profunctors over its `{1}` fiber. -/
def IsComposite {B : Cat.{0, 0}} (E : Over (Cat.of (↑B × Fin 3))) : Prop :=
  IsPushout (inc1_01 E) (inc1_12 E) (inc01 E) (inc12 E)

/-- The normal lax double functor `Π_f : Prof/B → Prof/A` is strong: `Π_{f × 3}` exists as a
right adjoint to pullback along `f × id₃` and preserves composite categories over `Fin 3`. -/
def IsStrongPiProf {B A : Cat.{0, 0}} (f : B ⟶ A) : Prop :=
  ∃ Pi3 : Over (Cat.of (↑B × Fin 3)) ⥤ Over (Cat.of (↑A × Fin 3)),
    Nonempty (Over.pullback (prodFin3 f) ⊣ Pi3) ∧
      ∀ E : Over (Cat.of (↑B × Fin 3)), IsComposite E → IsComposite (Pi3.obj E)

/-- Objects of the fiber of `f : B ⟶ A` over `a : A`. -/
abbrev Fiber {B A : Cat.{0, 0}} (f : B ⟶ A) (a : ↑A) : Type :=
  { b : ↑B // f.toFunctor.obj b = a }

/-- Lifts of a morphism `α : a₀ ⟶ a₁` in `A` to a morphism in `B` along `f`. -/
structure MorphLift {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) where
  dom : Fiber f a₀
  cod : Fiber f a₁
  hom : dom.1 ⟶ cod.1
  map_eq : f.toFunctor.map hom = eqToHom dom.2 ≫ α ≫ eqToHom cod.2.symm

/-- Factorizations `α = fst ≫ snd` in `A` through an object `mid` with empty fiber under `f`. -/
structure EmptyFact {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁) where
  mid : ↑A
  empty : IsEmpty (Fiber f mid)
  fst : a₀ ⟶ mid
  snd : mid ⟶ a₁
  comp_eq : fst ≫ snd = α

/-- Existence of a morphism in the category of empty-fiber factorizations of `α`. -/
def EmptyFactRel {B A : Cat.{0, 0}} (f : B ⟶ A) {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁)
    (x y : EmptyFact f α) : Prop :=
  ∃ γ : x.mid ⟶ y.mid, x.fst ≫ γ = y.fst ∧ γ ≫ y.snd = x.snd

/-- The exact necessary and sufficient condition on an exponentiable functor `f : B ⟶ A` for
`Π_f : Prof/B → Prof/A` to be a strong double functor. -/
def StrongCond {B A : Cat.{0, 0}} (f : B ⟶ A) : Prop :=
  (∀ a : ↑A, Finite (Fiber f a) ∧
    ∀ (b₀ b₁ : Fiber f a) (β : b₀.1 ⟶ b₁.1),
      f.toFunctor.map β = eqToHom (b₀.2.trans b₁.2.symm) →
      ∃ h : b₀.1 = b₁.1, β = eqToHom h) ∧
  (∀ {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁), (∀ h : a₀ = a₁, α ≠ eqToHom h) →
    Nonempty (MorphLift f α) →
    Subsingleton (MorphLift f α) ∧ Subsingleton (Fiber f a₀) ∧ Subsingleton (Fiber f a₁)) ∧
  (∀ {a₀ a₁ : ↑A} (α : a₀ ⟶ a₁), IsEmpty (MorphLift f α) →
    Nonempty (EmptyFact f α) ∧
      ∀ x y : EmptyFact f α, Relation.EqvGen (EmptyFactRel f α) x y)

/-- Characterization of when `Π_f : Prof/B → Prof/A` is a strong double functor, together with
the existence of exponentiable functors for which it fails to be strong. -/
theorem main :
    (∀ (B A : Cat.{0, 0}) (f : B ⟶ A),
      (Over.pullback f).IsLeftAdjoint → (IsStrongPiProf f ↔ StrongCond f)) ∧
    ¬ (∀ (B A : Cat.{0, 0}) (f : B ⟶ A),
      (Over.pullback f).IsLeftAdjoint → IsStrongPiProf f) := by
  sorry

end OMA.S_mo_268167
