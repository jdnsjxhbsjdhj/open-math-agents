import Mathlib

/-!
# What a kappa^+-c.c. forcing needs in order to violate GCH at aleph_omega

Source: https://mathoverflow.net/questions/287362
Credit: @Kay0k1

The post asks for a kappa^+-c.c. forcing P over a model V_1 in which kappa is inaccessible, such that in the extension
kappa is aleph_omega, GCH holds below, and 2^kappa is above kappa^+. The theorem gives ZFC constraints on such a P.

Part 1: if P is kappa^+-c.c. with a dense set E, then P has at most |E|^kappa names for subsets of a set
of size kappa that some condition forces to be pairwise distinct.
Part 2: hence, if P has a dense set of size at most 2^kappa, it does not raise the value of 2^kappa. So
either GCH at kappa fails in V_1 already, or P has no dense set of size 2^kappa.
Part 3: if 2^kappa = kappa^+ in V_1 and P adds kappa^++ subsets of kappa, then every dense subset of P has size at
least kappa^++.
Part 4: the chain condition asked for is the best possible one. If kappa is regular uncountable and all antichains
have size below kappa, every name for a function from omega to kappa is bounded by an ordinal below kappa, so kappa keeps
uncountable cofinality and does not become aleph_omega.

Conventions. Smaller conditions are stronger. A name for a subset of K assigns to each a in K a set of
conditions, and p forces a into it when that set is dense below p in the usual sense. A name for a function is a persistent
single valued relation R p n v, read as: p forces the value at n to be v.
Scope: the existence of the pair (V_1, V_2) of the post is not decided.
-/

namespace OMA.S_mo_287362

open Cardinal Order

universe u

/-- A set of pairwise incompatible conditions. -/
def Anti {P : Type u} [Preorder P] (W : Set P) : Prop :=
  ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ ∃ r, r ≤ a ∧ r ≤ b

/-- A set of conditions meeting every cone. -/
def DenseIn {P : Type u} [Preorder P] (E : Set P) : Prop := ∀ p, ∃ e ∈ E, e ≤ p

/-- The condition p forces a to belong to the set named by ν. -/
def ForcesMem {P K : Type u} [Preorder P] (p : P) (a : K) (ν : K → Set P) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ s ∈ ν a, r ≤ s

/-- The condition p forces a not to belong to the set named by ν. -/
def ForcesNotMem {P K : Type u} [Preorder P] (p : P) (a : K) (ν : K → Set P) : Prop :=
  ∀ q ≤ p, ¬ ForcesMem q a ν

/-- The condition p forces the sets named by ν and μ to be different. -/
def ForcesNe {P K : Type u} [Preorder P] (p : P) (ν μ : K → Set P) : Prop :=
  ∀ q ≤ p, ∃ r ≤ q, ∃ a, (ForcesMem r a ν ∧ ForcesNotMem r a μ) ∨ (ForcesMem r a μ ∧ ForcesNotMem r a ν)

/-- The condition p forces the sets named by the family ν to be pairwise different. -/
def ForcesDistinct {P K J : Type u} [Preorder P] (p : P) (ν : J → K → Set P) : Prop :=
  ∀ i j, i ≠ j → ForcesNe p (ν i) (ν j)

theorem main : ∀ (P : Type u) [Preorder P] (κ : Cardinal.{u}), ℵ₀ ≤ κ →
    ((∀ W : Set P, Anti W → #W ≤ κ) → ∀ (K J : Type u) (p : P) (ν : J → K → Set P), #K = κ →
      ForcesDistinct p ν →
        (∀ E : Set P, DenseIn E → #J ≤ max #E ℵ₀ ^ κ) ∧
        (∀ E : Set P, DenseIn E → #E ≤ 2 ^ κ → #J ≤ 2 ^ κ) ∧
        (2 ^ κ = succ κ → succ (succ κ) ≤ #J → ∀ E : Set P, DenseIn E → succ (succ κ) ≤ #E)) ∧
    (κ.IsRegular → ℵ₀ < κ → (∀ W : Set P, Anti W → #W < κ) →
      ∀ R : P → ℕ → κ.ord.ToType → Prop,
        (∀ p q n v, q ≤ p → R p n v → R q n v) → (∀ p n v w, R p n v → R p n w → v = w) →
          ∃ b, ∀ p n v, R p n v → v < b) := by
  sorry

end OMA.S_mo_287362
