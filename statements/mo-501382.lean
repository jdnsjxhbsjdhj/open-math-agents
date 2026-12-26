import Mathlib

/-!
# Automating diagrammatic proofs by rewriting strings of morphisms

Source: https://mathoverflow.net/questions/501382
Credit: @Kay0k1

The post asks for efforts to automate diagrammatic proofs and sketches a naive tool: specify rewriting rules,
accept two strings of morphisms, and rewrite one into the other.  As an example it gives the proof with three
rewriting steps that a dinatural transformation precomposed with a natural transformation is dinatural.
The survey part of the question is not a mathematical statement.  The theorem below is about the proposed tool.

A diagram shape is a quiver `V`, a string of morphisms is a path in `V`, a set of rules is a relation `r` between
parallel paths, and a rewriting step (`HomRel.CompClosure r`) replaces a part of a string by a rule.

(1) The tool is sound and complete: two strings can be joined by rewriting steps, used in both directions, if and
    only if they have the same composite in every category in which the rules hold.
(2) The naive search is a semi-decision procedure: if the neighbours of a string are listed, then the strings are
    equal if and only if the second one appears at some stage of the search.  With at most `k` neighbours for each
    string, stage `n` has at most `(k + 1) ^ n` strings.
(3) If the rules terminate and are locally confluent, then equality is decided without search: every string
    reduces to an irreducible one, and two strings are equal if and only if the irreducible strings, reached by any
    strategy, coincide.
(4) The example of the post is carried out by exactly three steps, and it gives the hexagon in every category.

Conventions: objects and strings live in `Type`.  Only strings of 1-morphisms are treated, not pasting
diagrams of higher cells.
-/

namespace OMA.S_mo_501382

open CategoryTheory

/-- One rewriting step inside a longer string. -/
abbrev Step {V : Type} [Quiver.{0} V] (r : HomRel (Paths V)) {a b : Paths V} (p q : a ⟶ b) : Prop :=
  HomRel.CompClosure r p q

/-- The rules hold for the interpretation `φ` of the diagram in the category `D`. -/
def Holds {V : Type} [Quiver.{0} V] (r : HomRel (Paths V)) {D : Type} [Category.{0} D] (φ : V ⥤q D) : Prop :=
  ∀ (x y : Paths V) (f g : x ⟶ y), r f g → (Paths.lift φ).map f = (Paths.lift φ).map g

/-- A string that cannot be rewritten. -/
def Irreducible {V : Type} [Quiver.{0} V] (r : HomRel (Paths V)) {a b : Paths V} (p : a ⟶ b) : Prop :=
  ∀ q : a ⟶ b, ¬ Step r p q

/-- The strings found from `p` after `n` rounds, where `nb` lists the neighbours of a string. -/
def search {X : Type} [DecidableEq X] (nb : X → Finset X) (p : X) : ℕ → Finset X
  | 0 => {p}
  | n + 1 => search nb p n ∪ (search nb p n).biUnion nb

/-- The objects in the example, for a morphism `f : X ⟶ Y` and functors `F`, `G`, `H` of two variables, the first one
contravariant.  For instance `Fyx` is `F(Y, X)`. -/
inductive Obj
  | Fyx | Fxx | Fyy | Gyx | Gxx | Gyy | Hxx | Hyy | Hxy

/-- The arrows in the example: the images of `f`, the components `α` of the natural transformation `F ⟶ G`, and the
components `δ` of the dinatural transformation from `G` to `H`. -/
inductive Arr : Obj → Obj → Type
  | F1 : Arr .Fyx .Fxx
  | F2 : Arr .Fyx .Fyy
  | αyx : Arr .Fyx .Gyx
  | αxx : Arr .Fxx .Gxx
  | αyy : Arr .Fyy .Gyy
  | G1 : Arr .Gyx .Gxx
  | G2 : Arr .Gyx .Gyy
  | δx : Arr .Gxx .Hxx
  | δy : Arr .Gyy .Hyy
  | H2 : Arr .Hxx .Hxy
  | H1 : Arr .Hyy .Hxy

instance : Quiver.{0} Obj := ⟨Arr⟩

/-- The string with one arrow. -/
def s {a b : Obj} (e : Arr a b) : (Paths.of Obj).obj a ⟶ (Paths.of Obj).obj b := (Paths.of Obj).map e

/-- The rules: naturality of `α` in each variable, and dinaturality of `δ`. -/
inductive Rule : HomRel (Paths Obj)
  | nat1 : Rule (s .F1 ≫ s .αxx) (s .αyx ≫ s .G1)
  | nat2 : Rule (s .F2 ≫ s .αyy) (s .αyx ≫ s .G2)
  | dinat : Rule (s .G1 ≫ s .δx ≫ s .H2) (s .G2 ≫ s .δy ≫ s .H1)

theorem main :
    -- (1)
    (∀ (V : Type) [Quiver.{0} V] (r : HomRel (Paths V)) (a b : Paths V) (p q : a ⟶ b),
      Relation.EqvGen (Step r) p q ↔
        ∀ (D : Type) [Category.{0} D] (φ : V ⥤q D), Holds r φ → (Paths.lift φ).map p = (Paths.lift φ).map q) ∧
    -- (2)
    (∀ (V : Type) [Quiver.{0} V] (r : HomRel (Paths V)) (a b : Paths V) [DecidableEq (a ⟶ b)]
      (nb : (a ⟶ b) → Finset (a ⟶ b)), (∀ p q, q ∈ nb p ↔ Step r p q ∨ Step r q p) →
        (∀ p q, Relation.EqvGen (Step r) p q ↔ ∃ n, q ∈ search nb p n) ∧
        ∀ k, (∀ p, (nb p).card ≤ k) → ∀ p n, (search nb p n).card ≤ (k + 1) ^ n) ∧
    -- (3)
    (∀ (V : Type) [Quiver.{0} V] (r : HomRel (Paths V)) (a b : Paths V),
      WellFounded (fun q p : a ⟶ b => Step r p q) →
      (∀ p q q' : a ⟶ b, Step r p q → Step r p q' →
        ∃ t, Relation.ReflTransGen (Step r) q t ∧ Relation.ReflTransGen (Step r) q' t) →
        (∀ p : a ⟶ b, ∃ p', Relation.ReflTransGen (Step r) p p' ∧ Irreducible r p') ∧
        ∀ p q p' q' : a ⟶ b, Relation.ReflTransGen (Step r) p p' → Irreducible r p' →
          Relation.ReflTransGen (Step r) q q' → Irreducible r q' →
            (Relation.EqvGen (Step r) p q ↔ p' = q')) ∧
    -- (4)
    (Step Rule (s .F1 ≫ s .αxx ≫ s .δx ≫ s .H2) (s .αyx ≫ s .G1 ≫ s .δx ≫ s .H2) ∧
      Step Rule (s .αyx ≫ s .G1 ≫ s .δx ≫ s .H2) (s .αyx ≫ s .G2 ≫ s .δy ≫ s .H1) ∧
      Step Rule (s .F2 ≫ s .αyy ≫ s .δy ≫ s .H1) (s .αyx ≫ s .G2 ≫ s .δy ≫ s .H1) ∧
      ∀ (D : Type) [Category.{0} D] (φ : Obj ⥤q D), Holds Rule φ →
        φ.map Arr.F1 ≫ φ.map Arr.αxx ≫ φ.map Arr.δx ≫ φ.map Arr.H2 =
          φ.map Arr.F2 ≫ φ.map Arr.αyy ≫ φ.map Arr.δy ≫ φ.map Arr.H1) := by
  sorry

end OMA.S_mo_501382
