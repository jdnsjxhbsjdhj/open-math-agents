import Mathlib

/-!
# Fast function forcing: at a point of the domain all names are bounded by the ground model

Source: https://mathoverflow.net/questions/287871
Credit: @Kay0k1

The post expects that Woodin's fast function forcing can kill Shelah cardinals, for this reason: to lift the embeddings one
wants to dominate each new function from k to k by a function of the ground model; the fast function is not dominated by any ground model function,
and the forcing does not have the k-chain condition.

main shows that this obstacle disappears at the points where the domination is needed.  Let k be inaccessible, let g be a name for a function from k
to k, and let g0 be any function from k to k in the ground model.  Then there is a function h from k to k in the ground model such that, for each inaccessible l < k,
some condition t with domain in the interval [l, k) and with t(l) ≥ g0(l) has the following property: every condition p that lives
below l is compatible with t, and the union of p and t forces g(l) ≤ h(l).

So a condition can make the fast function at l larger than any given ground model function, and at the same time bound the
value at l of any given name by a ground model function that does not depend on the generic filter below l.  In a lifting argument for an embedding j with critical point k this is
used with k in the place of l: the condition j(t)(k), chosen above k, bounds the value of j(g) at k by j(h)(k), and this is the
bound required for a Shelah cardinal.

Conventions.  Ordinals and conditions belong to the ground model.  Cond k p is Definition 2 of the post: p is a partial function
from k to k whose domain consists of inaccessible cardinals closed under p, and has fewer than l elements below each l in
the domain.  Le q p says that q extends p.  A name for a function from k to k is given by its forcing relation: D p a b stands for `p forces
g(a) = b'.  Only two properties of this relation are used: it passes to stronger conditions, and for each a < k the conditions
that decide g(a) are dense.  The union of p and t is glue l p t.

Scope: this refutes the heuristic argument of the post.  That the forcing preserves a given Shelah cardinal also needs a generic
filter over the target model of the embedding; this part is not formalized, and other variants of the forcing are not treated.
-/

namespace OMA.S_mo_287871

/-- a is an inaccessible cardinal, regarded as an ordinal. -/
def Inacc (a : Ordinal.{0}) : Prop := ∃ c : Cardinal.{0}, c.IsInaccessible ∧ a = c.ord

/-- Partial functions on ordinals. -/
abbrev PF := Ordinal.{0} → Option Ordinal.{0}

def dom (p : PF) : Set Ordinal.{0} := {a | p a ≠ none}

/-- Conditions of the fast function forcing on k. -/
structure Cond (k : Ordinal.{0}) (p : PF) : Prop where
  maps : ∀ a v, p a = some v → a < k ∧ v < k
  inacc : ∀ a ∈ dom p, Inacc a
  closed : ∀ a ∈ dom p, ∀ b v, p b = some v → b < a → v < a
  small : ∀ a ∈ dom p, Cardinal.mk (dom p ∩ Set.Iio a : Set Ordinal.{0}) < Cardinal.lift.{1} a.card

/-- q extends p. -/
def Le (q p : PF) : Prop := ∀ a v, p a = some v → q a = some v

/-- D is the forcing relation of a name g for a function from k to k: D p a b means that p forces g(a) = b. -/
structure Name (k : Ordinal.{0}) (D : PF → Ordinal.{0} → Ordinal.{0} → Prop) : Prop where
  mono : ∀ p q, Cond k p → Cond k q → Le q p → ∀ a b, D p a b → D q a b
  dense : ∀ p, Cond k p → ∀ a < k, ∃ q, Cond k q ∧ Le q p ∧ ∃ b < k, D q a b

/-- p is a condition that lives below l. -/
def Below (k l : Ordinal.{0}) (p : PF) : Prop :=
  Cond k p ∧ (∀ a v, p a = some v → a < l ∧ v < l) ∧ Cardinal.mk (dom p) < Cardinal.lift.{1} l.card

open Classical in
/-- The union of p, restricted to l, and t, restricted to the ordinals from l on. -/
noncomputable def glue (l : Ordinal.{0}) (p t : PF) : PF := fun a => if a < l then p a else t a

theorem main :
    ∀ k : Ordinal.{0}, Inacc k → ∀ D, Name k D →
      ∀ g0 : Ordinal.{0} → Ordinal.{0}, (∀ a < k, g0 a < k) →
      ∃ h : Ordinal.{0} → Ordinal.{0}, (∀ a < k, h a < k) ∧
        ∀ l < k, Inacc l → ∃ t, Cond k t ∧ (∀ a ∈ dom t, l ≤ a) ∧ (∃ d, g0 l ≤ d ∧ t l = some d) ∧
          ∀ p, Below k l p → Cond k (glue l p t) ∧ Le (glue l p t) p ∧ Le (glue l p t) t ∧
            -- the union of p and t forces that the value of the name at l is at most h(l)
            ∀ q, Cond k q → Le q (glue l p t) → ∃ r, Cond k r ∧ Le r q ∧ ∃ b ≤ h l, D r l b := by
  sorry

end OMA.S_mo_287871
