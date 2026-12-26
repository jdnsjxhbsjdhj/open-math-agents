import Mathlib

/-!
# The axiom V = Ultimate L does not single out one universe

Source: https://mathoverflow.net/questions/447749

The question is whether the truth of Woodin's axiom `V = Ultimate L` would collapse the set theoretic multiverse of Hamkins to
one universe, or whether a universe satisfying it could be one of many in a larger multiverse.

In the multiverse view of Hamkins a universe is a model of set theory. `V = Ultimate L` is, in Woodin's formulation, a sentence
of the language of set theory. The theorem below holds for every theory `T` in this language which proves extensionality and
the existence of the empty set and of `x ∪ {y}`, so in particular for ZFC with large cardinals and `V = Ultimate L`.

`main` states: if `T` has a model, then it has models of every infinite cardinality, and as many as there are real numbers
countable models which are pairwise not isomorphic, all with infinite descending membership chains. Second, starting with any
universe `V` there are as many countable universes, pairwise not isomorphic, in which exactly the same sentences are true as in
`V`. So neither the axiom `V = Ultimate L` nor the totality of all truths of `V` reduces the multiverse to one universe.
-/

namespace OMA.S_mo_447749

open FirstOrder Cardinal

/-- The only nonlogical symbol: a binary relation. -/
inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The language of set theory. -/
def LSet : FirstOrder.Language.{0, 0} := ⟨fun _ => Empty, MemRel⟩

/-- The membership relation of a structure. -/
def Mem {M : Type*} [LSet.Structure M] (x y : M) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := LSet) (MemRel.mem : LSet.Relations 2) ![x, y]

/-- Extensionality, empty set, and existence of `x ∪ {y}`. -/
def Basic (M : Type*) [LSet.Structure M] : Prop :=
  (∀ x y : M, (∀ z, Mem z x ↔ Mem z y) → x = y) ∧ (∃ e : M, ∀ z, ¬ Mem z e) ∧
    ∀ x y : M, ∃ z : M, ∀ u, Mem u z ↔ Mem u x ∨ u = y

/-- There is an infinite descending chain for the membership relation (seen from outside). -/
def IllFounded (M : Type*) [LSet.Structure M] : Prop := ∃ s : ℕ → M, ∀ n, Mem (s (n + 1)) (s n)

theorem main :
    (∀ T : LSet.Theory, T.IsSatisfiable → (∀ (M : Type) [LSet.Structure M] [Nonempty M], M ⊨ T → Basic M) →
      (∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → ∃ N : FirstOrder.Language.Theory.ModelType.{0, 0, 0} T, #N = κ) ∧
      ∃ U : Set ℕ → FirstOrder.Language.Theory.ModelType.{0, 0, 0} T,
        (∀ A, Countable (U A) ∧ IllFounded (U A)) ∧ ∀ A B, A ≠ B → IsEmpty (U A ≃[LSet] U B)) ∧
    (∀ (V : Type*) [LSet.Structure V] [Nonempty V], Basic V →
      ∃ U : Set ℕ → FirstOrder.Language.Theory.ModelType.{0, 0, 0} (∅ : LSet.Theory),
        (∀ A, Countable (U A) ∧ IllFounded (U A) ∧ ∀ σ : LSet.Sentence, U A ⊨ σ ↔ V ⊨ σ) ∧
        ∀ A B, A ≠ B → IsEmpty (U A ≃[LSet] U B)) := by
  sorry

end OMA.S_mo_447749
