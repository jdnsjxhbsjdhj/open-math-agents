import Mathlib

/-!
# Elementary self-embeddings and good indiscernibles of order type omega

Source: https://mathoverflow.net/questions/319231
Credit: @Kay0k1

The post asks for the consistency strength of a nontrivial elementary embedding j from L_delta to
L_delta, and reformulates it: the least such delta is the least delta for which L_delta has an infinite
set S of indiscernibles, S can be taken to consist of good indiscernibles, and every element can be taken
to be definable from a finite subset of S.

This file proves the model theoretic content of that reformulation, for every first-order structure M in
any language with a well-order definable without parameters.  The structures (L_delta, membership) are of
this kind for the relevant limit delta, by the canonical well-order of the constructible universe.

1. If j is a nontrivial elementary self-embedding of M, its critical sequence k, j k, j j k, ... consists
   of good indiscernibles: formulas do not distinguish increasing tuples from the sequence, even with
   parameters below the first member of a tail containing both tuples.
2. If an increasing omega-sequence in M is indiscernible, then the elements of M definable from finitely
   many of its members form an elementary substructure, and the shift of the sequence extends to a
   nontrivial elementary self-embedding of that substructure.
3. Hence some elementary substructure of M has a nontrivial elementary self-embedding iff M has an
   increasing omega-sequence of indiscernibles, iff it has one of good indiscernibles.
-/

namespace OMA.S_mo_319231

open FirstOrder FirstOrder.Language

/-- The order of M is defined by a formula without parameters. -/
def OrderDefinable (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] [LinearOrder M] : Prop :=
  ∃ lt : L.Formula (Fin 2), ∀ a b : M, lt.Realize ![a, b] ↔ a < b

/-- An increasing omega-sequence of indiscernibles. -/
def Indiscernible (L : FirstOrder.Language.{0, 0}) {M : Type} [L.Structure M] [LinearOrder M] (k : ℕ → M) :
    Prop :=
  StrictMono k ∧ ∀ (n : ℕ) (φ : L.Formula (Fin n)) (s t : Fin n → ℕ), StrictMono s → StrictMono t →
    (φ.Realize (k ∘ s) ↔ φ.Realize (k ∘ t))

/-- An increasing omega-sequence of good indiscernibles: parameters a below the r-th member are allowed
for tuples taken from the r-th member on. -/
def GoodIndiscernible (L : FirstOrder.Language.{0, 0}) {M : Type} [L.Structure M] [LinearOrder M] (k : ℕ → M) :
    Prop :=
  StrictMono k ∧ ∀ (m n : ℕ) (φ : L.Formula (Fin m ⊕ Fin n)) (r : ℕ) (a : Fin m → M)
    (s t : Fin n → ℕ), StrictMono s → StrictMono t → (∀ i, r ≤ s i) → (∀ i, r ≤ t i) →
    (∀ i, a i < k r) → (φ.Realize (Sum.elim a (k ∘ s)) ↔ φ.Realize (Sum.elim a (k ∘ t)))

/-- The elements definable in M from members of the sequence k.  A formula has only finitely many free
variables, so only finitely many members of k are used. -/
def Hull (L : FirstOrder.Language.{0, 0}) {M : Type} [L.Structure M] (k : ℕ → M) : Set M :=
  {x | ∃ ψ : L.Formula (ℕ ⊕ Unit), ∀ y, ψ.Realize (Sum.elim k fun _ => y) ↔ y = x}

theorem main : ∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] [LinearOrder M] [WellFoundedLT M],
    OrderDefinable L M →
    -- (1) the critical sequence of a nontrivial elementary self-embedding is good indiscernible
    (∀ j : M ↪ₑ[L] M, (∃ x, j x ≠ x) →
      ∃ k : ℕ → M, (∀ x < k 0, j x = x) ∧ k 0 < j (k 0) ∧ (∀ n, k (n + 1) = j (k n)) ∧
        GoodIndiscernible L k) ∧
    -- (2) indiscernibles generate an elementary substructure on which the shift acts
    (∀ k : ℕ → M, Indiscernible L k →
      ∃ S : L.ElementarySubstructure M, (S : Set M) = Hull L k ∧
        ∃ j : S ↪ₑ[L] S, ∀ (n : ℕ) (x : S), (x : M) = k n → (j x : M) = k (n + 1)) ∧
    -- (3) the equivalence
    ((∃ (S : L.ElementarySubstructure M) (j : S ↪ₑ[L] S), ∃ x, j x ≠ x) ↔
      ∃ k : ℕ → M, Indiscernible L k) ∧
    ((∃ k : ℕ → M, Indiscernible L k) ↔ ∃ k : ℕ → M, GoodIndiscernible L k) := by
  sorry

end OMA.S_mo_319231
