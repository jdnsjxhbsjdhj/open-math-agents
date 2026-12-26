import Mathlib

/-!
# Muller's theory ARC of sets and classes is conservative over ZFC

Source: https://mathoverflow.net/questions/422777
Credit: @Kay0k1

F. A. Muller (Sets, Classes and Categories, 2001) adds to Ackermann's theory a stronger class
separation schema, regularity and choice, and claims that the resulting theory ARC proves more about
sets than ZFC.  The post asks if it is correct that this theory proves the consistency of ZFC, and
if there is still a step up in strength after adding large cardinal axioms on both sides.  The
theorem says that ARC proves nothing new about sets, with or without further axioms for sets: every
model `M` of ZFC embeds elementarily into the sets of a model of ARC.

* `ZFC M`: the axioms of ZFC, with Separation and Replacement for formulas with parameters.
* `ARC N V`: the axioms of section 4.2 of the paper.  The objects of `N` are classes, and the class
  `V` is the class of all sets.  `ext`: extensionality for classes; `compl`: members and subclasses
  of sets are sets; `clsSep`: separation from any class, by any formula, with any classes, also
  `V`, as parameters; `ackSet`: if a formula that does not mention `V` and has only sets as
  parameters holds only for sets, then these sets form a set; `reg`, `choice`: regularity and
  choice for sets.
* The elements of `V` carry the membership relation of `N`.
-/

namespace OMA.S_mo_422777

open FirstOrder

inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language of set theory. -/
def Lset : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemRel⟩

section

variable {M : Type} [Lset.Structure M]

/-- Membership. -/
def me (x y : M) : Prop := FirstOrder.Language.Structure.RelMap (L := Lset) MemRel.mem ![x, y]

/-- `X` is a family of nonempty pairwise disjoint sets. -/
def Disj (X : M) : Prop := (∀ x, me x X → ∃ z, me z x) ∧
  ∀ x y z, me x X → me y X → me z x → me z y → x = y

/-- `c` has exactly one element in common with each element of `X`. -/
def Choice (X c : M) : Prop := ∀ x, me x X → ∃ y, ∀ z, (me z x ∧ me z c) ↔ z = y

/-- The elements of `V` with the membership relation of `M`. -/
instance (V : M) : Lset.Structure {x : M // me x V} where
  funMap := fun f _ => Empty.elim f
  RelMap := fun r v => FirstOrder.Language.Structure.RelMap (L := Lset) r fun i => (v i).1

end

structure ZFC (M : Type) [Lset.Structure M] : Prop where
  ext : ∀ x y : M, (∀ z, me z x ↔ me z y) → x = y
  found : ∀ a : M, (∃ x, me x a) → ∃ x, me x a ∧ ∀ y, me y a → ¬ me y x
  pair : ∀ x y : M, ∃ z, ∀ w, me w z ↔ w = x ∨ w = y
  union : ∀ a : M, ∃ b, ∀ z, me z b ↔ ∃ x, me x a ∧ me z x
  pow : ∀ a : M, ∃ b, ∀ x, me x b ↔ ∀ z, me z x → me z a
  inf : ∃ w : M, (∃ e, me e w ∧ ∀ z, ¬ me z e) ∧
    ∀ x, me x w → ∃ y, me y w ∧ ∀ z, me z y ↔ me z x ∨ z = x
  sep : ∀ S : Set M, Set.Definable₁ (Set.univ : Set M) Lset S →
    ∀ a, ∃ b, ∀ z, me z b ↔ me z a ∧ z ∈ S
  repl : ∀ R : M → M → Prop,
    Set.Definable (Set.univ : Set M) Lset {v : Fin 2 → M | R (v 0) (v 1)} →
    ∀ a, (∀ x, me x a → ∃! y, R x y) → ∃ b, ∀ y, me y b ↔ ∃ x, me x a ∧ R x y
  choice : ∀ X : M, Disj X → ∃ c, Choice X c

structure ARC (N : Type) [Lset.Structure N] (V : N) : Prop where
  ext : ∀ x y : N, (∀ z, me z x ↔ me z y) → x = y
  compl : ∀ x y : N, me x V → (me y x ∨ ∀ z, me z y → me z x) → me y V
  clsSep : ∀ S : Set N, Set.Definable₁ (Set.univ : Set N) Lset S →
    ∀ Z, ∃ A, ∀ x, me x A ↔ me x Z ∧ x ∈ S
  ackSet : ∀ S : Set N, Set.Definable₁ {x : N | me x V} Lset S → (∀ x ∈ S, me x V) →
    ∃ s, me s V ∧ ∀ x, me x s ↔ x ∈ S
  reg : ∀ a, me a V → (∃ x, me x a) → ∃ x, me x a ∧ ∀ y, me y a → ¬ me y x
  choice : ∀ X, me X V → Disj X → ∃ c, me c V ∧ Choice X c

theorem main :
    -- every model of ZFC is an elementary submodel of the sets of a model of ARC
    (∀ (M : Type) [Lset.Structure M], ZFC M → ∃ (N : Type) (_ : Lset.Structure N) (V : N),
      ARC N V ∧ Nonempty (M ↪ₑ[Lset] {x : N // me x V})) ∧
    -- a sentence that ARC proves about the sets is a theorem of ZFC
    (∀ φ : Lset.Sentence,
      (∀ (N : Type) [Lset.Structure N] (V : N), ARC N V → {x : N // me x V} ⊨ φ) →
      ∀ (M : Type) [Lset.Structure M], ZFC M → M ⊨ φ) ∧
    -- if ZFC together with further axioms has a model, then so has ARC with these axioms for sets
    ∀ T : Lset.Theory, (∃ (M : Type) (_ : Lset.Structure M), ZFC M ∧ M ⊨ T) →
      ∃ (N : Type) (_ : Lset.Structure N) (V : N), ARC N V ∧ {x : N // me x V} ⊨ T := by
  sorry

end OMA.S_mo_422777
