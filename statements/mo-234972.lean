import Mathlib.CategoryTheory.Triangulated.Generators
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# What kind of K-theory is this?

Source: https://mathoverflow.net/questions/234972 (Vivek Shende, CC BY-SA 3.0)
Credit: @PianothShaveck

Use the derived interpretation suggested by the dg example. Generators
are classical generators of the perfect category. Presentations by their
endomorphism dg algebras have the canonical Morita identifications with
the common enhancement. Work in the Morita homotopy category: arrows in
GL are its isomorphisms (invertible bimodules up to derived isomorphism);
elementary arrows are the canonical changes of presentation. See
B. Keller, On dg categories, §4, for this convention. The calculation
is uniform in the ambient category and the presentations. No choice of a
strict model of bimodule tensor product is needed.

Compute the quotient identifying elementary arrows with identities,
retaining objects up to elementary moves. The object invariant is a
positive hull, not the thick hull. The arrow invariant is an automorphism
of the common Morita object, i.e. a derived Picard element. Every such
element occurs uniquely for each fixed pair of presentations and these
coordinates preserve composition.

The last two assertions give a link to ordinary K₀. Test simultaneously
with all triangle-additive functions, including the universal class map.
The subgroup spanned by the classes is well defined on object orbits.
When a finite generating family exists every finite list of classes of
objects has the same span as some generating family, for all tests at once.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped ZeroObject

namespace OMA.S_mo_234972

universe v u w z

variable {T : Type u} [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
  [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T]

def covers (l : List T) (P : T → Prop) : Prop := ∀ X ∈ l, P X

/-- Finite classical generation, expressed by the universal property of thick closure. -/
def generates (l : List T) : Prop :=
  ∀ (P : ObjectProperty T) [P.IsTriangulated] [P.IsStableUnderRetracts],
    covers l P → ∀ X, P X

abbrev Frame (T : Type u) [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
    [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T] :=
  {l : List T // generates l}

/-- Unordered finite families with multiplicities. In an elementary row operation
the source slot is retained. The other slot is the one being replaced. -/
inductive Move : List T → List T → Prop
  | perm {l m} : l.Perm m → Move l m
  | zero (l) : Move l (0 :: l)
  | cone {l} (A : Triangle T) : A ∈ distTriang T → A.obj₁ ∈ l →
      Move (A.obj₂ :: l) (A.obj₃ :: l)
  | symm {l m} : Move l m → Move m l
  | trans {l m n} : Move l m → Move m n → Move l n

/-- Close under extensions and cones, without imposing negative shifts or retracts. -/
def positive (P : T → Prop) : Prop :=
  P 0 ∧ ∀ A : Triangle T, A ∈ distTriang T → P A.obj₁ → (P A.obj₂ ↔ P A.obj₃)

def hull (l : List T) : T → Prop :=
  fun X => ∀ P : T → Prop, positive P → covers l P → P X

def sameSpans (l m : List T) : Prop :=
  ∀ (G : Type u) [AddCommGroup G] (c : T → G),
    (∀ A : Triangle T, A ∈ distTriang T → c A.obj₂ = c A.obj₁ + c A.obj₃) →
    ∀ H : AddSubgroup G, covers l (fun X => c X ∈ H) ↔ covers m (fun X => c X ∈ H)

section
variable {M : Type w} [Category.{z} M] {B : M} {A : Frame T → M}
  (e : ∀ l, A l ≅ B)

def coord {l m : Frame T} (f : A l ≅ A m) : B ≅ B :=
  (e l).symm ≪≫ f ≪≫ e m

/-- Equality in the elementary quotient: change both ends by elementary
zigzags, composing with their canonical Morita arrows. -/
def sameArrow {l m l' m' : Frame T} (f : A l ≅ A m) (g : A l' ≅ A m') : Prop :=
  Move l.val l'.val ∧ Move m.val m'.val ∧
  (e l' ≪≫ (e l).symm) ≪≫ f ≪≫ (e m ≪≫ (e m').symm) = g

end

theorem main :
    ∀ (T : Type u) [Category.{v} T] [HasZeroObject T] [HasShift T ℤ] [Preadditive T]
      [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T],
    (∀ l m : List T, Move l m ↔ hull l = hull m) ∧
    (∀ l m : List T, Move l m → (generates l ↔ generates m)) ∧
    (∀ (M : Type w) [Category.{z} M] (B : M) (A : Frame T → M) (e : ∀ l, A l ≅ B),
      (∀ (l m l' m' : Frame T) (f : A l ≅ A m) (g : A l' ≅ A m'),
        sameArrow e f g ↔ hull l.val = hull l'.val ∧ hull m.val = hull m'.val ∧
          coord e f = coord e g) ∧
      (∀ (l m : Frame T) (u : B ≅ B), ∃! f : A l ≅ A m, coord e f = u) ∧
      (∀ (l m n : Frame T) (f : A l ≅ A m) (g : A m ≅ A n),
        coord e (f ≪≫ g) = coord e f ≪≫ coord e g)) ∧
    (∀ l m : List T, Move l m → sameSpans l m) ∧
    (Nonempty (Frame T) → ∀ l : List T, ∃ m : Frame T, sameSpans l m.val) := by
  sorry

end OMA.S_mo_234972
