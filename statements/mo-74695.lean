import Mathlib

/-!
# Splitting compactness of a cardinal into a tree half and a strong limit half

Source: https://mathoverflow.net/questions/74695
Credit: @Kay0k1

The post asks how PFA can say at the same time that omega_2 is very compact (tree properties of the
Viale-Weiss kind) and very incompact (the theory of a generic filter G for a poset P: every subtheory of
size less than omega_2 has a model, the whole theory does not).

Infinitary propositional theories are given in clause form: a clause is a set of literals (x, b), read
as the disjunction of the statements x = b, and a theory is a set of clauses.  ClauseCompact k says: a
theory of any size whose clauses have fewer than k literals is satisfiable as soon as all its
subtheories of size less than k are.  TP k is the two-cardinal tree property for all index sets L: every
thin P_k(L)-list has a cofinal branch.

1. For regular k, ClauseCompact k holds iff k is a strong limit and TP k holds.  The two halves are
   the two sides of the post: PFA gives the tree half at omega_2 and refutes the strong limit half.
2. If k <= 2^l, there is a theory with l variables, with clauses of size l, all of whose subtheories of
   size less than k are satisfiable, and which is not satisfiable.  So if the continuum is at least
   aleph_2, compactness of omega_2 fails already for countable clauses in countably many variables, no
   matter which tree properties omega_2 has.
3. The theory of the post.  For a poset P and a family of subsets DD, the clauses genTheory P DD are
   satisfiable iff some filter of P meets all members of DD.  If P is atomless the theory with all dense
   sets is not satisfiable, but if the forcing axiom for P and fewer than k dense sets holds, then all
   subtheories of size less than k are satisfiable.  If moreover P has size less than k, then k is not
   clause compact, so k is not a strong limit or TP k fails.
4. If the model may have unnamed elements, as the post suspects, the theory of all dense sets is always
   satisfiable: P embeds in an order Q with a filter meeting an enlargement of each subset of P.

Scope: the tree property is the one for thin lists, not SP or ISP for slender lists, and the theorem that
PFA implies it at omega_2 is not formalized.
-/

namespace OMA.S_mo_74695

open Cardinal

universe u

/-- The assignment v satisfies the clause c, a disjunction of literals. -/
def Holds {V : Type u} (v : V → Bool) (c : Set (V × Bool)) : Prop := ∃ l ∈ c, v l.1 = l.2

/-- The theory T, a set of clauses, is satisfiable. -/
def Sat {V : Type u} (T : Set (Set (V × Bool))) : Prop := ∃ v : V → Bool, ∀ c ∈ T, Holds v c

/-- All subtheories of size less than k are satisfiable. -/
def SmallSat (k : Cardinal.{u}) {V : Type u} (T : Set (Set (V × Bool))) : Prop :=
  ∀ T' ⊆ T, #T' < k → Sat T'

/-- Compactness of k for theories of arbitrary size with clauses of size less than k. -/
def ClauseCompact (k : Cardinal.{u}) : Prop :=
  ∀ (V : Type u) (T : Set (Set (V × Bool))), (∀ c ∈ T, #c < k) → SmallSat k T → Sat T

/-- C is club in P_k(L), the set of subsets of L of size less than k. -/
def IsClub (k : Cardinal.{u}) {L : Type u} (C : Set (Set L)) : Prop :=
  (∀ c ∈ C, #c < k) ∧ (∀ a : Set L, #a < k → ∃ c ∈ C, a ⊆ c) ∧
    ∀ S ⊆ C, S.Nonempty → IsChain (· ⊆ ·) S → #S < k → ⋃₀ S ∈ C

/-- The traces on c of the sets d a, for a in P_k(L) containing c. -/
def traces (k : Cardinal.{u}) {L : Type u} (d : Set L → Set L) (c : Set L) : Set (Set L) :=
  {e | ∃ a : Set L, #a < k ∧ c ⊆ a ∧ e = d a ∩ c}

/-- The two-cardinal tree property of k, for all index sets: each thin list has a cofinal branch. -/
def TP (k : Cardinal.{u}) : Prop :=
  ∀ (L : Type u) (d : Set L → Set L), (∀ a : Set L, #a < k → d a ⊆ a) →
    (∃ C, IsClub k C ∧ ∀ c ∈ C, #(traces k d c) < k) →
    ∃ b : Set L, ∀ c : Set L, #c < k → b ∩ c ∈ traces k d c

/-- Filters of a partial order. -/
def IsFilt {P : Type u} [PartialOrder P] (G : Set P) : Prop :=
  G.Nonempty ∧ (∀ p ∈ G, ∀ q, p ≤ q → q ∈ G) ∧ ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q

/-- Dense subsets. -/
def IsDense {P : Type u} [PartialOrder P] (D : Set P) : Prop := ∀ p, ∃ q ∈ D, q ≤ p

/-- Each condition has two incompatible extensions. -/
def Atomless (P : Type u) [PartialOrder P] : Prop :=
  ∀ p : P, ∃ q r : P, q ≤ p ∧ r ≤ p ∧ ¬ ∃ s, s ≤ q ∧ s ≤ r

/-- The theory of the post, with a variable for each statement that p is in G: G is nonempty, upward
closed and downward directed, and G meets each member of DD. -/
def genTheory (P : Type u) [PartialOrder P] (DD : Set (Set P)) : Set (Set (P × Bool)) :=
  {c | c = {l | l.2 = true}} ∪
  {c | ∃ p q, p ≤ q ∧ c = {(p, false), (q, true)}} ∪
  {c | ∃ p q, c = {(p, false), (q, false)} ∪ {l | l.1 ≤ p ∧ l.1 ≤ q ∧ l.2 = true}} ∪
  {c | ∃ D ∈ DD, c = {l | l.1 ∈ D ∧ l.2 = true}}

/-- The forcing axiom for P and families of fewer than k dense sets. -/
def FA (k : Cardinal.{u}) (P : Type u) [PartialOrder P] : Prop :=
  ∀ DD : Set (Set P), (∀ D ∈ DD, IsDense D) → #DD < k → ∃ G, IsFilt G ∧ ∀ D ∈ DD, (G ∩ D).Nonempty

theorem main :
    -- (1) compactness = strong limit + tree property
    (∀ k : Cardinal.{u}, k.IsRegular → (ClauseCompact k ↔ (∀ l < k, 2 ^ l < k) ∧ TP k)) ∧
    -- (2) incompactness from the failure of the strong limit half
    (∀ k l : Cardinal.{u}, k ≤ 2 ^ l → ∃ (V : Type u) (T : Set (Set (V × Bool))),
      #V = l ∧ (∀ c ∈ T, #c = l) ∧ SmallSat k T ∧ ¬ Sat T) ∧
    -- (3) the theory of a generic filter
    (∀ (P : Type u) [PartialOrder P],
      (∀ DD : Set (Set P), Sat (genTheory P DD) ↔ ∃ G, IsFilt G ∧ ∀ D ∈ DD, (G ∩ D).Nonempty) ∧
      (Atomless P → ¬ Sat (genTheory P {D | IsDense D})) ∧
      ∀ k : Cardinal.{u}, ℵ₀ ≤ k → FA k P → SmallSat k (genTheory P {D | IsDense D}) ∧
        (Atomless P → #P < k → ¬ ClauseCompact k)) ∧
    -- (4) unnamed elements
    ∀ (P : Type u) [PartialOrder P], ∃ (Q : Type u) (_ : PartialOrder Q) (i : P ↪o Q)
      (E : Set P → Set Q) (G : Set Q), IsFilt G ∧ ∀ D, i ⁻¹' (E D) = D ∧ (G ∩ E D).Nonempty := by
  sorry

end OMA.S_mo_74695
