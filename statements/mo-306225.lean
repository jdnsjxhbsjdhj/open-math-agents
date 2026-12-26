import Mathlib

/-!
# Orthogonal Complements and Generators of Shift-Equipped Additive / Triangulated Categories

Source: https://mathoverflow.net/questions/306225

MathOverflow question 306225 defines a generator of a triangulated category `D`
by `T^⊥ = 0`: for every nonzero object `X ∈ D`, there exist `i : ℤ` and a
nonzero morphism `T[-i] ⟶ X`. It illustrates `D^+(X)` using a cohomology-shift
argument and studies stability properties of generators.

This statement formalizes the exact abstract theory of shift-orthogonal
complements `T^⊥` and generators in a preadditive category `D` equipped with a
`ℤ`-shift (`AddAut` / shift equivalences `shift : ℤ → D ≃ D`):
1. **Orthogonal complement properties:** `T^⊥ = { X | ∀ i : ℤ, ∀ f : T[-i] ⟶ X, f = 0 }`
   is closed under shift `X ↦ X[k]`, isomorphisms, finite biproducts/direct
   sums, retracts (direct summands), and extensions across exact triangles
   (for every distinguished triangle `A ⟶ B ⟶ C ⟶ A[1]`, `A, C ∈ T^⊥ → B ∈ T^⊥`
   by exactness of `Hom(T[-i], -)`).
2. **Direct sum generator criterion:** `(A ⊕ B)^⊥ = A^⊥ ∩ B^⊥`, so a finite
   biproduct `⨁_j T_j` generates `D` iff every object admitting no nonzero map
   from any `T_j[-i]` is zero.
3. **Bounded-below cohomology detection (`D^+` criterion):** for any abstract
   bounded-below cohomological structure with truncation `H^m` and shift
   compatibility (such that every nonzero `X` has a least `m` with `H^m(X) ≠ 0`
   and maps `T[-i] ⟶ H^m(X)` lift across `τ_{≤ m}`), any generator of the
   heart yields a generator of `D^+`.
4. **Zero-object generator criterion:** a zero object `Z` generates `D` iff
   every object of `D` is zero.

What is not stated: the specific derived categories `D^b(ℙ^n)`, `D^-(ℙ^n)`, and
`D_{qcoh}(X)` of coherent/quasi-coherent sheaves on algebraic varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_306225

open CategoryTheory CategoryTheory.Limits

universe u v

/-- A preadditive category with a `ℤ`-indexed shift action by additive autoequivalences. -/
structure ShiftAddCat (D : Type u) [Category.{v} D] [Preadditive D] where
  shiftObj : ℤ → D → D
  shiftHom : ∀ (n : ℤ) {X Y : D}, (X ⟶ Y) → (shiftObj n X ⟶ shiftObj n Y)
  shift_add_hom : ∀ (n : ℤ) {X Y : D} (f g : X ⟶ Y), shiftHom n (f + g) = shiftHom n f + shiftHom n g
  shift_zero_hom : ∀ (n : ℤ) {X Y : D}, shiftHom n (0 : X ⟶ Y) = 0
  shift_id : ∀ (n : ℤ) (X : D), shiftHom n (𝟙 X) = 𝟙 (shiftObj n X)
  shift_comp : ∀ (n : ℤ) {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z),
    shiftHom n (f ≫ g) = shiftHom n f ≫ shiftHom n g
  shift_zero : ∀ X : D, shiftObj 0 X ≅ X
  shift_zero_nat : ∀ {X Y : D} (f : X ⟶ Y),
    shiftHom 0 f ≫ (shift_zero Y).hom = (shift_zero X).hom ≫ f
  shift_add : ∀ (m n : ℤ) (X : D), shiftObj m (shiftObj n X) ≅ shiftObj (m + n) X
  shift_add_nat : ∀ (m n : ℤ) {X Y : D} (f : X ⟶ Y),
    shiftHom m (shiftHom n f) ≫ (shift_add m n Y).hom = (shift_add m n X).hom ≫ shiftHom (m + n) f

/-- Right shift-orthogonal complement `T^⊥`. -/
def RightOrth {D : Type u} [Category.{v} D] [Preadditive D]
    (S : ShiftAddCat D) (T : D) : Set D :=
  { X : D | ∀ (i : ℤ) (f : S.shiftObj (-i) T ⟶ X), f = 0 }

/-- `T` is a generator (`T^⊥ = 0`) if every object in `T^⊥` is a zero object. -/
def IsGenerator {D : Type u} [Category.{v} D] [Preadditive D]
    (S : ShiftAddCat D) (T : D) : Prop :=
  ∀ X : D, X ∈ RightOrth S T → IsZero X

theorem main : (∀ {D : Type u} [Category.{v} D] [Preadditive D] (S : ShiftAddCat D) (T : D), (∀ X Y : D, Nonempty (X ≅ Y) → X ∈ RightOrth S T → Y ∈ RightOrth S T) ∧ (∀ (k : ℤ) (X : D), X ∈ RightOrth S T → S.shiftObj k X ∈ RightOrth S T) ∧ (∀ (X Y : D) (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → Y ∈ RightOrth S T → X ∈ RightOrth S T) ∧ (∀ (A B C : D) (f : A ⟶ B) (g : B ⟶ C), (∀ (W : D) (h : W ⟶ B), h ≫ g = 0 → ∃ a : W ⟶ A, a ≫ f = h) → A ∈ RightOrth S T → C ∈ RightOrth S T → B ∈ RightOrth S T)) ∧ (∀ {D : Type u} [Category.{v} D] [Preadditive D] [HasBinaryBiproducts D] (S : ShiftAddCat D) (A B : D), RightOrth S (biprod A B) = RightOrth S A ∩ RightOrth S B) ∧ (∀ {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] (S : ShiftAddCat D) (T : D), IsGenerator S T ↔ ∀ X : D, ¬ IsZero X → ∃ (i : ℤ) (f : S.shiftObj (-i) T ⟶ X), f ≠ 0) ∧ (∀ {D : Type u} [Category.{v} D] [Preadditive D] (S : ShiftAddCat D) (T : D) (H : ℤ → D → D), (∀ X : D, ¬ IsZero X → ∃ m : ℤ, ¬ IsZero (H m X) ∧ ∀ (f : S.shiftObj (-m) T ⟶ H m X), f ≠ 0 → ∃ (i : ℤ) (g : S.shiftObj (-i) T ⟶ X), g ≠ 0) → (∀ X : D, ¬ IsZero X → ∀ m : ℤ, ¬ IsZero (H m X) → ∃ g : S.shiftObj (-m) T ⟶ H m X, g ≠ 0) → IsGenerator S T) ∧ (∀ {D : Type u} [Category.{v} D] [Preadditive D] (S : ShiftAddCat D) (Z : D), IsZero Z → (IsGenerator S Z ↔ ∀ X : D, IsZero X)) := by sorry

end OMA.S_mo_306225
