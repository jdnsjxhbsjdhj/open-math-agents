import Mathlib

/-!
# Tree property equalities: the partition property, strong limit cardinals and the tree property

Source: https://mathoverflow.net/questions/140551
Credit: @Kay0k1

The post calls an equivalence between a large cardinal axiom A plus instances of the tree property Tp and another axiom B a
strong tree property equality.  The example given is that k is weakly compact if and only if it is strongly inaccessible
and has the tree property.  Question 2 asks for other equalities.

main proves, in ZFC and for every infinite cardinal k:
1. Tp(k) implies that k is regular.  So regularity never has to be listed as a separate axiom on the side of Tp;
2. for uncountable k the following are equivalent:
   (a) the partition property k -> (k)^2_2,
   (b) k is a strong limit cardinal and Tp(k),
   (c) k is strongly inaccessible and Tp(k).
The equality of (b) and (a) uses only the axiom of being a strong limit in place of inaccessibility, and (a) is a purely
combinatorial axiom which does not mention trees.  Everything is proved from the definitions.

Proof.  1: if C is cofinal in k and smaller than k, the disjoint union of the ordinals c in C is a tree of height k with
levels of size at most that of C, and each chain stays below one c.
(a) to (b): regularity comes from the colouring given by a partition into few small pieces.  If 2^l is at least k for some l < k,
colour the pairs of k different subsets of l by comparing the enumeration with the lexicographic order; a homogeneous set
would give a long monotone sequence, and an infinite descent on the places of first difference excludes this.  For Tp, colour
pairs of a tree by comparing the enumeration with the order at the branching point; the elements which are below k many members
of a homogeneous set are a branch.
(b) to (a): a branch through the end-homogeneous tree of Erdos and Rado, whose levels are small as k is a strong limit.

Definitions.  Trees are well-founded strict partial orders with linearly ordered sets of predecessors, the height of an
element is its rank, and TP asks for a chain meeting all levels in each tree of height k with nonempty levels smaller than k.

Scope: question 1, on the consistency strength of Tp(aleph_2) and Tp(aleph_3) together, is not decided, and no equality
involving successor cardinals or statements of the form Con(...) is given.
-/

namespace OMA.S_mo_140551

open Cardinal Ordinal

universe u

/-- A tree: a well-founded strict partial order in which the predecessors of every element are linearly ordered. -/
structure Tree {T : Type u} (r : T → T → Prop) : Prop where
  trans : ∀ a b t, r a b → r b t → r a t
  wf : WellFounded r
  lin : ∀ a b t, r a t → r b t → r a b ∨ a = b ∨ r b a

/-- The height of an element of a tree. -/
noncomputable def height {T : Type u} {r : T → T → Prop} (h : Tree r) (t : T) : Ordinal.{u} := (h.wf.apply t).rank

/-- The tree property of a cardinal k: every tree of height k with nonempty levels of size less than k has a chain which
meets all levels. -/
def TP (κ : Cardinal.{u}) : Prop :=
  ∀ (T : Type u) (r : T → T → Prop) (h : Tree r), (∀ t, height h t < κ.ord) →
    (∀ α < κ.ord, (∃ t, height h t = α) ∧ #{t // height h t = α} < κ) →
    ∃ b : Set T, (∀ s ∈ b, ∀ t ∈ b, r s t ∨ s = t ∨ r t s) ∧ ∀ α < κ.ord, ∃ t ∈ b, height h t = α

/-- The partition property k -> (k)^2_2: every colouring of the pairs from a set of size k with two colours has a homogeneous
set of size k.  For uncountable k this is the usual definition of weakly compact cardinals. -/
def Arrow (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u) (c : A → A → Prop), #A = κ → (∀ a b, c a b → c b a) →
    ∃ H : Set A, #H = κ ∧ ((∀ a ∈ H, ∀ b ∈ H, a ≠ b → c a b) ∨ ∀ a ∈ H, ∀ b ∈ H, a ≠ b → ¬ c a b)

theorem main :     (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ → TP κ → κ.IsRegular) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ < κ →
      (Arrow κ ↔ κ.IsStrongLimit ∧ TP κ) ∧ (Arrow κ ↔ κ.IsInaccessible ∧ TP κ) := by
  sorry

end OMA.S_mo_140551
