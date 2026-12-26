import Mathlib

/-!
# Bousfield localisation at a ring spectrum: towers of modules compute the localisation

Source: https://math.stackexchange.com/questions/4945262
Credit: @Kay0k1

The question asks for a concrete description of the Bousfield localisation of a spectrum X at the Eilenberg-Mac Lane spectrum HZ (the same
question makes sense at HZ/p), and notes that bounded below spectra are HZ-local, by induction along a tower.

Mathlib has no category of spectra, so main is stated for any category C with the formal structure of the homotopy category of spectra:
C is pretriangulated and monoidal, and smashing with the object E is an exact functor.  E carries a map eta from the unit object.
Acyclic, local, equivalence and localisation have their usual meaning with respect to E.  A unital module is an object M with a map
from E tensor M to M that satisfies the unit law up to homotopy; every module over the ring spectrum HZ or HZ/p gives one.
A module tower is a tower X 0, X 1, X 2, ... with X 0 = 0 in which the fibre of each map X (n+1) to X n is a shift of a unital module.
The Postnikov tower of a spectrum with homotopy groups bounded below is of this kind for E = HZ.

1. Shifts of unital modules are local.
2. The homotopy limit of a module tower is local.
3. An equivalence from X to the homotopy limit of a module tower is the localisation of X.  This is the concrete description.
4. An equivalence induces bijections on maps into local objects, and two localisations of X are isomorphic by a unique isomorphism under X.
5. The localisation of X is zero exactly if X is acyclic.
-/

namespace OMA.S_mse_4945262

open CategoryTheory Category Limits Pretriangulated MonoidalCategory

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C]

section defs

variable [Preadditive C]

/-- A is E-acyclic: the smash product of E and A is zero. -/
def Acyclic (E A : C) : Prop := IsZero (E ⊗ A)

/-- X is E-local: every map from an E-acyclic object to X is zero. -/
def IsLocal (E X : C) : Prop := ∀ A : C, Acyclic E A → ∀ f : A ⟶ X, f = 0

/-- f is an E-equivalence: it becomes an isomorphism after smashing with E. -/
def Equivalence (E : C) {X Y : C} (f : X ⟶ Y) : Prop := IsIso (E ◁ f)

/-- l from X to Y is a Bousfield localisation of X at E. -/
def IsLocalisation (E : C) {X Y : C} (l : X ⟶ Y) : Prop := Equivalence E l ∧ IsLocal E Y

/-- M has an action of E that satisfies the unit law for eta. -/
def UnitalModule {E : C} (eta : 𝟙_ C ⟶ E) (M : C) : Prop :=
  ∃ a : E ⊗ M ⟶ M, (λ_ M).inv ≫ (eta ▷ M) ≫ a = 𝟙 M

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A tower that starts at zero and whose successive fibres K are shifts of unital modules. -/
def ModuleTower {E : C} (eta : 𝟙_ C ⟶ E) (X : ℕ → C) (p : ∀ n, X (n + 1) ⟶ X n) : Prop :=
  IsZero (X 0) ∧ ∀ n, ∃ (M K : C) (m : ℤ) (i : K ⟶ X (n + 1)) (d : X n ⟶ K⟦(1 : ℤ)⟧),
    UnitalModule eta M ∧ Nonempty (K ≅ M⟦m⟧) ∧ Triangle.mk i (p n) d ∈ distTriang C

/-- P with the maps pr n is a homotopy limit of the tower: it is the fibre of (identity minus shift) on the product. -/
def IsHoLim (X : ℕ → C) (p : ∀ n, X (n + 1) ⟶ X n) [HasProduct X] (P : C) (pr : ∀ n, P ⟶ X n) : Prop :=
  ∃ d : ∏ᶜ X ⟶ P⟦(1 : ℤ)⟧,
    Triangle.mk (Pi.lift pr) (𝟙 (∏ᶜ X) - Pi.lift (fun n => Pi.π X (n + 1) ≫ p n)) d ∈ distTriang C

end defs

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
      (E : C) [(tensorLeft E).CommShift ℤ] [(tensorLeft E).IsTriangulated] (eta : 𝟙_ C ⟶ E),
    -- shifts of modules are local
    (∀ (M : C) (m : ℤ), UnitalModule eta M → IsLocal E (M⟦m⟧)) ∧
    -- homotopy limits of module towers are local
    (∀ (X : ℕ → C) (p : ∀ n, X (n + 1) ⟶ X n) [HasProduct X] (P : C) (pr : ∀ n, P ⟶ X n),
      ModuleTower eta X p → IsHoLim X p P pr →
        IsLocal E P ∧ ∀ (Y : C) (l : Y ⟶ P), Equivalence E l → IsLocalisation E l) ∧
    -- the universal property
    (∀ (X Y Z : C) (l : X ⟶ Y), Equivalence E l → IsLocal E Z → Function.Bijective (fun g : Y ⟶ Z => l ≫ g)) ∧
    -- uniqueness of the localisation
    (∀ (X Y Z : C) (l : X ⟶ Y) (k : X ⟶ Z), IsLocalisation E l → IsLocalisation E k → ∃! e : Y ≅ Z, l ≫ e.hom = k) ∧
    -- the localisation vanishes exactly on acyclic objects
    (∀ (X Y : C) (l : X ⟶ Y), IsLocalisation E l → (IsZero Y ↔ Acyclic E X)) := by
  sorry

end OMA.S_mse_4945262
