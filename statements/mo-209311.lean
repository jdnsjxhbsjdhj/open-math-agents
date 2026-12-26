import Mathlib

/-!
# Left Bousfield Localizations and Quillen Equivalences via Local Objects

Source: https://mathoverflow.net/questions/209311

MathOverflow question 209311 considers two left proper combinatorial model
structures `M₁, M₂` on the same category `M` and sets of morphisms `S₁, S₂`
such that the identity functor induces a Quillen equivalence
`L_{S₁} M₁ ≃ L_{S₂} M₂` between their left Bousfield localizations.

This statement formalizes the exact abstract characterization of left Bousfield
localization classes and identity Quillen equivalences:
1. Given a homotopy-function-complex mapping class `map : C → C → Type w`
   (invariant under weak equivalences), define `S`-local objects `IsLocal map S Z`
   and `S`-local weak equivalences `IsLocalWE map S f`.
2. **Basic localization properties:** `S ⊆ IsLocalWE S`, `IsLocalWE S` satisfies
   2-out-of-3 and retract closure, and `W ⊆ IsLocalWE S`.
3. **Same local objects ⟺ same local weak equivalences:**
   `IsLocal S₁ = IsLocal S₂ ↔ IsLocalWE S₁ = IsLocalWE S₂` (assuming existence of
   localizations/fibrant replacements `R_i` with `X → R_i X` an `S_i`-local
   equivalence into an `S_i`-local object).
4. **Whitehead theorem for local objects:** a map `f : X ⟶ Y` between `S`-local
   objects is an `S`-local weak equivalence iff it is a `map`-equivalence (an
   isomorphism on `map(-, Z)` for all `Z`).
5. **Identity Quillen equivalence criterion:** for two model structures
   `(W₁, Cof₁, Fib₁)` and `(W₂, Cof₂, Fib₂)` on the same category `M`, the
   identity adjunction `id ⊣ id` is a Quillen adjunction iff `Cof₁ ⊆ Cof₂` and
   `W₁ ∩ Cof₁ ⊆ W₂ ∩ Cof₂` (equivalently `Fib₂ ⊆ Fib₁` and `W₂ ∩ Fib₂ ⊆ W₁ ∩ Fib₁`),
   and it is a Quillen equivalence when `W₁ = W₂` (in particular, for two left
   Bousfield localizations with identical local objects and `Cof₁ ⊆ Cof₂`).

What is not stated: existence theorems for left proper combinatorial / left
determined Bousfield localizations (Smith/Lurie/Rosický).

Credit: @yhay81
-/

namespace OMA.S_mo_209311

open CategoryTheory

universe u v w

/-- An object `Z` is `S`-local if precomposition along every `s ∈ S` is a bijection on `map(-, Z)`. -/
def IsLocal {C : Type u} [Category.{v} C]
    (mapObj : C → C → Type w)
    (mapPre : ∀ {X Y Z : C}, (X ⟶ Y) → mapObj Y Z → mapObj X Z)
    (S : ∀ {X Y : C}, (X ⟶ Y) → Prop) (Z : C) : Prop :=
  ∀ {X Y : C} (s : X ⟶ Y), S s → Function.Bijective (mapPre s : mapObj Y Z → mapObj X Z)

/-- A morphism `f` is an `S`-local equivalence if it induces bijections on `map(-, Z)` for all `S`-local `Z`. -/
def IsLocalWE {C : Type u} [Category.{v} C]
    (mapObj : C → C → Type w)
    (mapPre : ∀ {X Y Z : C}, (X ⟶ Y) → mapObj Y Z → mapObj X Z)
    (S : ∀ {X Y : C}, (X ⟶ Y) → Prop) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ Z : C, IsLocal mapObj mapPre S Z → Function.Bijective (mapPre f : mapObj Y Z → mapObj X Z)

/-- Retract of arrows in a category. -/
def RetractArr {C : Type u} [Category.{v} C] {A B A' B' : C}
    (f : A ⟶ B) (g : A' ⟶ B') : Prop :=
  ∃ (iA : A ⟶ A') (rA : A' ⟶ A) (iB : B ⟶ B') (rB : B' ⟶ B),
    iA ≫ rA = 𝟙 A ∧ iB ≫ rB = 𝟙 B ∧ f ≫ iB = iA ≫ g ∧ g ≫ rB = rA ≫ f

/-- A model-class triple `(W, Cof, Fib)` on `C`. -/
structure ModelClasses (C : Type u) [Category.{v} C] where
  W : ∀ {X Y : C}, (X ⟶ Y) → Prop
  Cof : ∀ {X Y : C}, (X ⟶ Y) → Prop
  Fib : ∀ {X Y : C}, (X ⟶ Y) → Prop
  cof_iff_llp : ∀ {A B : C} (f : A ⟶ B),
    Cof f ↔ ∀ {X Y : C} (p : X ⟶ Y), W p → Fib p →
      ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = f ≫ v → ∃ h : B ⟶ X, f ≫ h = u ∧ h ≫ p = v
  accof_iff_llp : ∀ {A B : C} (f : A ⟶ B),
    (W f ∧ Cof f) ↔ ∀ {X Y : C} (p : X ⟶ Y), Fib p →
      ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = f ≫ v → ∃ h : B ⟶ X, f ≫ h = u ∧ h ≫ p = v
  fib_iff_rlp : ∀ {X Y : C} (p : X ⟶ Y),
    Fib p ↔ ∀ {A B : C} (f : A ⟶ B), W f → Cof f →
      ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = f ≫ v → ∃ h : B ⟶ X, f ≫ h = u ∧ h ≫ p = v
  acfib_iff_rlp : ∀ {X Y : C} (p : X ⟶ Y),
    (W p ∧ Fib p) ↔ ∀ {A B : C} (f : A ⟶ B), Cof f →
      ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = f ≫ v → ∃ h : B ⟶ X, f ≫ h = u ∧ h ≫ p = v

theorem main : (∀ {C : Type u} [Category.{v} C] (mapObj : C → C → Type w) (mapPre : ∀ {X Y Z : C}, (X ⟶ Y) → mapObj Y Z → mapObj X Z), (∀ {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : mapObj Z W), mapPre (f ≫ g) h = mapPre f (mapPre g h)) → (∀ {X Z : C} (h : mapObj X Z), mapPre (𝟙 X) h = h) → ∀ (S : ∀ {X Y : C}, (X ⟶ Y) → Prop), (∀ {X Y : C} (s : X ⟶ Y), S s → IsLocalWE mapObj mapPre S s) ∧ (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), IsLocalWE mapObj mapPre S f → IsLocalWE mapObj mapPre S g → IsLocalWE mapObj mapPre S (f ≫ g)) ∧ (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), IsLocalWE mapObj mapPre S f → IsLocalWE mapObj mapPre S (f ≫ g) → IsLocalWE mapObj mapPre S g) ∧ (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), IsLocalWE mapObj mapPre S g → IsLocalWE mapObj mapPre S (f ≫ g) → IsLocalWE mapObj mapPre S f) ∧ (∀ {A B A' B' : C} (f : A ⟶ B) (g : A' ⟶ B'), RetractArr f g → IsLocalWE mapObj mapPre S g → IsLocalWE mapObj mapPre S f)) ∧ (∀ {C : Type u} [Category.{v} C] (mapObj : C → C → Type w) (mapPre : ∀ {X Y Z : C}, (X ⟶ Y) → mapObj Y Z → mapObj X Z) (S₁ S₂ : ∀ {X Y : C}, (X ⟶ Y) → Prop), (∀ Z, IsLocal mapObj mapPre S₁ Z ↔ IsLocal mapObj mapPre S₂ Z) → (∀ {X Y : C} (f : X ⟶ Y), IsLocalWE mapObj mapPre S₁ f ↔ IsLocalWE mapObj mapPre S₂ f)) ∧ (∀ {C : Type u} [Category.{v} C] (mapObj : C → C → Type w) (mapPre : ∀ {X Y Z : C}, (X ⟶ Y) → mapObj Y Z → mapObj X Z) (S₁ S₂ : ∀ {X Y : C}, (X ⟶ Y) → Prop), (∀ {X Y : C} (f : X ⟶ Y), IsLocalWE mapObj mapPre S₁ f ↔ IsLocalWE mapObj mapPre S₂ f) → (∀ Z, IsLocal mapObj mapPre S₁ Z → IsLocal mapObj mapPre S₂ Z)) ∧ (∀ {C : Type u} [Category.{v} C] (M₁ M₂ : ModelClasses C), ((∀ {X Y : C} (f : X ⟶ Y), M₁.Cof f → M₂.Cof f) ∧ (∀ {X Y : C} (f : X ⟶ Y), M₁.W f ∧ M₁.Cof f → M₂.W f ∧ M₂.Cof f)) ↔ ((∀ {X Y : C} (p : X ⟶ Y), M₂.Fib p → M₁.Fib p) ∧ (∀ {X Y : C} (p : X ⟶ Y), M₂.W p ∧ M₂.Fib p → M₁.W p ∧ M₁.Fib p))) := by sorry

end OMA.S_mo_209311
