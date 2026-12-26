import Mathlib

/-!
# No first-order list of 2-categorical axioms characterises the homotopy 2-category of quasicategories

Source: https://mathoverflow.net/questions/345951

The question asks whether the homotopy (2,2)-category of (infinity,1)-categories is, up to equivalence, the
only 2-category satisfying some list of axioms phrased with 1-categorical and 2-categorical concepts.

Here the homotopy 2-category is the strict bicategory `SSet.QCat` of Mathlib (Riehl-Verity). `Lang` is the
first-order language of bicategories: one sort of cells of dimension 0, 1, 2, with source, target,
identities, compositions, whiskerings, unitors and associators as operations. Main proves that there is a
strict 2-category D which satisfies exactly the same `Lang`-sentences as `SSet.QCat` and is not biequivalent
to it. So no set of axioms, finite or infinite, that is first-order in this language can characterise it.
The same holds for every bicategory with uncountably many pairwise inequivalent objects.

Axioms that quantify over external collections (all small diagrams, all pseudofunctors to Cat, all
cardinals) are not first-order in this sense, and main says nothing about them.
-/

namespace OMA.S_mo_345951

open CategoryTheory Bicategory

/-- All cells of a bicategory, of dimensions 0, 1 and 2. -/
inductive Cell (B : Type 1) [Bicategory.{0, 0} B] : Type 1
  | ob (a : B) : Cell B
  | mor {a b : B} (f : a ⟶ b) : Cell B
  | cell {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : Cell B

/-- The operation symbols of the language of bicategories, by arity. -/
inductive Op : ℕ → Type
  | src : Op 1
  | tgt : Op 1
  | one : Op 1
  | leftUnitor : Op 1
  | leftUnitorInv : Op 1
  | rightUnitor : Op 1
  | rightUnitorInv : Op 1
  | comp : Op 2
  | vcomp : Op 2
  | whiskerLeft : Op 2
  | whiskerRight : Op 2
  | assoc : Op 3
  | assocInv : Op 3

/-- The first-order language of bicategories. -/
def Lang : FirstOrder.Language := ⟨Op, fun _ => Empty⟩

namespace Cell

variable {B : Type 1} [Bicategory.{0, 0} B]

/-- Source of a cell; an object is its own source. -/
def src : Cell B → Cell B
  | ob a => ob a
  | mor (a := a) _ => ob a
  | cell (f := f) _ => mor f

/-- Target of a cell; an object is its own target. -/
def tgt : Cell B → Cell B
  | ob a => ob a
  | mor (b := b) _ => ob b
  | cell (g := g) _ => mor g

/-- Identity 1-cell of an object, identity 2-cell of a 1-cell. -/
def one : Cell B → Cell B
  | ob a => mor (𝟙 a)
  | mor f => cell (𝟙 f)
  | cell η => cell η

/-- Left unitor. This and the next three operations fix the cells of dimension other than 1. -/
def lu : Cell B → Cell B
  | mor f => cell (λ_ f).hom
  | x => x

/-- Inverse left unitor. -/
def luInv : Cell B → Cell B
  | mor f => cell (λ_ f).inv
  | x => x

/-- Right unitor. -/
def ru : Cell B → Cell B
  | mor f => cell (ρ_ f).hom
  | x => x

/-- Inverse right unitor. -/
def ruInv : Cell B → Cell B
  | mor f => cell (ρ_ f).inv
  | x => x

open Classical in
/-- Composition of 1-cells. Where it is not defined, the value is the first argument. -/
noncomputable def comp : Cell B → Cell B → Cell B
  | mor (b := b) f, mor (a := b') g =>
      if h : b = b' then by subst h; exact mor (f ≫ g) else mor f
  | x, _ => x

open Classical in
/-- Vertical composition of 2-cells. -/
noncomputable def vcomp : Cell B → Cell B → Cell B
  | cell (g := g) η, cell (f := g') θ =>
      if h : mor g = mor g' then by cases h; exact cell (η ≫ θ) else cell η
  | x, _ => x

open Classical in
/-- Whiskering `f ◁ η` of a 2-cell by a 1-cell on the left. -/
noncomputable def wl : Cell B → Cell B → Cell B
  | mor (b := b) f, cell (a := b') η =>
      if h : b = b' then by subst h; exact cell (f ◁ η) else mor f
  | x, _ => x

open Classical in
/-- Whiskering `η ▷ h` of a 2-cell by a 1-cell on the right. -/
noncomputable def wr : Cell B → Cell B → Cell B
  | cell (b := b) η, mor (a := b') k =>
      if h : b = b' then by subst h; exact cell (η ▷ k) else cell η
  | x, _ => x

open Classical in
/-- The associator of three composable 1-cells. -/
noncomputable def as : Cell B → Cell B → Cell B → Cell B
  | mor (b := b) f, mor (a := b') (b := c) g, mor (a := c') k =>
      if h : b = b' ∧ c = c' then by
        obtain ⟨h, h'⟩ := h; subst h; subst h'; exact cell (α_ f g k).hom else mor f
  | x, _, _ => x

open Classical in
/-- The inverse associator of three composable 1-cells. -/
noncomputable def asInv : Cell B → Cell B → Cell B → Cell B
  | mor (b := b) f, mor (a := b') (b := c) g, mor (a := c') k =>
      if h : b = b' ∧ c = c' then by
        obtain ⟨h, h'⟩ := h; subst h; subst h'; exact cell (α_ f g k).inv else mor f
  | x, _, _ => x

end Cell

/-- The cells of a bicategory form a first-order structure for `Lang`. -/
noncomputable instance (B : Type 1) [Bicategory.{0, 0} B] : Lang.Structure (Cell B) where
  funMap {_} o := match o with
    | .src => fun v => (v 0).src
    | .tgt => fun v => (v 0).tgt
    | .one => fun v => (v 0).one
    | .leftUnitor => fun v => (v 0).lu
    | .leftUnitorInv => fun v => (v 0).luInv
    | .rightUnitor => fun v => (v 0).ru
    | .rightUnitorInv => fun v => (v 0).ruInv
    | .comp => fun v => (v 0).comp (v 1)
    | .vcomp => fun v => (v 0).vcomp (v 1)
    | .whiskerLeft => fun v => (v 0).wl (v 1)
    | .whiskerRight => fun v => (v 0).wr (v 1)
    | .assoc => fun v => (v 0).as (v 1) (v 2)
    | .assocInv => fun v => (v 0).asInv (v 1) (v 2)
  RelMap {_} r := nomatch r

/-- There is a bicategory `D` (strict if `B` is) with countably many cells which satisfies the same sentences of
the first-order language of bicategories as `B`, while no pseudofunctor `D ⥤ B` is essentially surjective
on objects up to equivalence and no pseudofunctor `B ⥤ D` reflects equivalence of objects.
In particular there is no biequivalence between `D` and `B` in either direction. -/
def HasInequivalentTwin (B : Type 1) [Bicategory.{0, 0} B] : Prop :=
  ∃ (D : Type 1) (_ : Bicategory.{0, 0} D),
    Countable (Cell D) ∧ (Bicategory.Strict B → Bicategory.Strict D) ∧
    Lang.ElementarilyEquivalent (Cell D) (Cell B) ∧
    (¬ ∃ F : Pseudofunctor D B, ∀ b : B, ∃ d : D, Nonempty (F.obj d ≌ b)) ∧
    ¬ ∃ F : Pseudofunctor B D, ∀ a b : B, Nonempty (F.obj a ≌ F.obj b) → Nonempty (a ≌ b)

theorem main :
    HasInequivalentTwin SSet.QCat.{0} ∧
    ∀ (B : Type 1) [Bicategory.{0, 0} B],
      (∃ s : Set B, ¬ s.Countable ∧ s.Pairwise fun a b => IsEmpty (a ≌ b)) →
      HasInequivalentTwin B := by
  sorry

end OMA.S_mo_345951
