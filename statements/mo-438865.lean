import Mathlib

/-!
# Universal classes for elementary embeddings of the universe

Source: https://mathoverflow.net/questions/438865
Credit: @Kay0k1

The post asks, over Goedel-Bernays set theory without choice, (Q1) whether there can be a class J whose
fibres J_a contain every (Sigma_1-)elementary j from V to V, and (Q2) whether all elementary embeddings can
be the members J_x of the algebra generated from one of them by composition and by the application
j, k |-> j^+[k], where x ranges over the free algebra of names on one generator.

(V, membership) is a type M with a binary relation E that is extensional, has unordered pairs, and has
induction for the classes of fixed points.  The embeddings form a family Emb containing the identity,
each of whose members preserves E in both directions and preserves unordered pairs.  This covers both the
family of Sigma_1-elementary and the family of fully elementary class embeddings.

1. Q2 holds as stated iff the identity is the only embedding.  So it refutes nontrivial
   embeddings, and it is as consistent as their nonexistence (Kunen: GB with choice).
2. If the identity is the only embedding then Q1 holds as well.
3. In the presence of nontrivial embeddings, the obstruction in the post is proved in a general form, a
   uniform Suzuki theorem.  Let M be any first-order structure, such as (V, membership, J), with a definable
   linearly ordered class of ordinals whose definable nonempty subclasses have least members.  If j_q is
   a uniformly definable family of maps, then no nonempty definable class of codes q consists of
   elementary self-embeddings of M that move an ordinal.  All set parameters q are allowed.
-/

namespace OMA.S_mo_438865

open FirstOrder FirstOrder.Language

variable {M : Type} (E : M → M → Prop)

/-- p is the unordered pair of x and y. -/
def IsPair (p x y : M) : Prop := ∀ z, E z p ↔ z = x ∨ z = y

/-- q is the Kuratowski ordered pair of x and y. -/
def IsOPair (q x y : M) : Prop := ∃ s t, IsPair E s x x ∧ IsPair E t x y ∧ IsPair E q s t

/-- The graph of a class function, as a class of ordered pairs. -/
def Graph (k : M → M) : Set M := {z | ∃ u, IsOPair E z u (k u)}

/-- The class j^+[K], the union of the sets j s over all sets s contained in the class K.  It is enough
to take s to be K intersected with the levels of the von Neumann hierarchy. -/
def Plus (j : M → M) (K : Set M) : Set M := {z | ∃ s, (∀ w, E w s → w ∈ K) ∧ E z (j s)}

/-- What is used about the universe and about its family Emb of elementary embeddings. -/
structure Universe (Emb : Set (M → M)) : Prop where
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  pair : ∀ x y, ∃ p, IsPair E p x y
  id_mem : id ∈ Emb
  mem_iff : ∀ j ∈ Emb, ∀ x y, E (j x) (j y) ↔ E x y
  map_pair : ∀ j ∈ Emb, ∀ p x y, IsPair E p x y → IsPair E (j p) (j x) (j y)
  induction : ∀ j ∈ Emb, (∀ x, (∀ y, E y x → j y = y) → j x = x) → ∀ x, j x = x

/-- Names for the members of the free algebra on one generator with two operations. -/
inductive Name : Type
  | gen : Name
  | comp : Name → Name → Name
  | app : Name → Name → Name

/-- The principle of the second question: J names all embeddings. -/
def Generated (Emb : Set (M → M)) (J : Name → M → M) : Prop :=
  (∀ x, J x ∈ Emb) ∧ (∀ x y, J (.comp x y) = J x ∘ J y) ∧
    (∀ x y, Graph E (J (.app x y)) = Plus E (J x) (Graph E (J y))) ∧ ∀ j ∈ Emb, ∃ x, j = J x

theorem main :
    -- (1) the second question: the principle holds iff there is no nontrivial embedding
    (∀ (M : Type) (E : M → M → Prop) (Emb : Set (M → M)), Universe E Emb →
      ((∃ J, Generated E Emb J) ↔ ∀ j ∈ Emb, j = id)) ∧
    -- (2) the first question without nontrivial embeddings
    (∀ (M : Type) [Nonempty M] (E : M → M → Prop) (Emb : Set (M → M)), Universe E Emb →
      (∀ j ∈ Emb, j = id) →
      ∃ J : Set (M × M), ∀ j ∈ Emb, ∃ a, Graph E j = {b | (a, b) ∈ J}) ∧
    -- (3) no definable class of codes for nontrivial elementary embeddings
    (∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] (On : L.Formula (Fin 1))
      (lt : L.Formula (Fin 2)),
      (∀ a b : M, On.Realize ![a] → On.Realize ![b] →
        lt.Realize ![a, b] ∨ a = b ∨ lt.Realize ![b, a]) →
      (∀ θ : L.Formula (Fin 1), (∃ a : M, On.Realize ![a] ∧ θ.Realize ![a]) →
        ∃ a : M, On.Realize ![a] ∧ θ.Realize ![a] ∧
          ∀ b : M, On.Realize ![b] → θ.Realize ![b] → ¬ lt.Realize ![b, a]) →
      ∀ (J : L.Formula (Fin 3)) (code : L.Formula (Fin 1)),
        (∀ q : M, code.Realize ![q] → ∃ j : M ↪ₑ[L] M,
          (∀ x y, J.Realize ![q, x, y] ↔ j x = y) ∧ ∃ a, On.Realize ![a] ∧ j a ≠ a) →
        ∀ q : M, ¬ code.Realize ![q]) := by
  sorry

end OMA.S_mo_438865
