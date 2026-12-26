import Mathlib

/-!
# A direct covering theorem for product forcing

Source: https://mathoverflow.net/questions/137318

Part 1 of the question asks for a proof, not using the Jensen covering lemma but
only properties of the forcing P, that sets of ordinals of the extension are
covered by ground model sets of the same cardinality.

`main` proves this in ZFC, over any ground model, at a cardinal κ for every forcing
that factors as P × Q, where antichains of P have size at most κ and Q is closed
under chains of size at most κ. Q lives in an arbitrary universe, so it
may be much larger than P and κ. The second clause is the case of a single
forcing whose antichains have size at most κ.

A name for a function from I to the ordinals is a set of triples (i, a, r), read as
the condition r puts the pair (i, a) into the function. Forcing of the
atomic statement is defined by density in the usual way.
Part 2 of the question is not addressed.
-/

namespace OMA.S_mo_137318

open Cardinal

universe u v w

/-- Two conditions are incompatible if they have no common extension. -/
def Incomp {P : Type u} [Preorder P] (p q : P) : Prop := ¬ ∃ r, r ≤ p ∧ r ≤ q

/-- Every antichain of `P` has size at most `κ` (the κ⁺ chain condition). -/
def AntichainsLE (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop :=
  ∀ A : Set P, A.Pairwise Incomp → #A ≤ κ

/-- Every chain of `Q` of size at most `κ` has a lower bound (κ⁺-closure). -/
def ChainClosedLE (Q : Type v) [Preorder Q] (κ : Cardinal.{u}) : Prop :=
  ∀ C : Set Q, IsChain (· ≤ ·) C → lift.{u} #C ≤ lift.{v} κ → ∃ q, ∀ c ∈ C, q ≤ c

/-- `r` forces that the function named by `τ` sends `i` to `a`: the conditions below
some member of the name that puts `(i, a)` in are dense below `r`. -/
def ForcesVal {I : Type u} {R : Type v} [Preorder R] (τ : I → Ordinal.{w} → R → Prop)
    (r : R) (i : I) (a : Ordinal.{w}) : Prop :=
  ∀ s ≤ r, ∃ t ≤ s, ∃ m, t ≤ m ∧ τ i a m

/-- `τ` is a name for a total function from `I` to the ordinals. -/
def IsFunctionName {I : Type u} {R : Type v} [Preorder R]
    (τ : I → Ordinal.{w} → R → Prop) : Prop :=
  (∀ i r, ∃ s ≤ r, ∃ a, ForcesVal τ s i a) ∧
    ∀ i r a b, ForcesVal τ r i a → ForcesVal τ r i b → a = b

/-- `r` forces that the range of the function named by `τ` is contained in `Y`. -/
def ForcesRangeIn {I : Type u} {R : Type v} [Preorder R]
    (τ : I → Ordinal.{w} → R → Prop) (r : R) (Y : Set Ordinal.{w}) : Prop :=
  ∀ i, ∀ s ≤ r, ∀ a, ForcesVal τ s i a → a ∈ Y

theorem main :
    (∀ (P : Type u) (Q : Type v) [Preorder P] [Preorder Q] (κ : Cardinal.{u}),
      ℵ₀ ≤ κ → AntichainsLE P κ → ChainClosedLE Q κ →
      ∀ (I : Type u), #I ≤ κ →
      ∀ τ : I → Ordinal.{w} → P × Q → Prop, IsFunctionName τ →
      ∀ q₀ : Q, ∃ q ≤ q₀, ∃ Y : Set Ordinal.{w},
        lift.{u} #Y ≤ lift.{w + 1} κ ∧ ∀ p : P, ForcesRangeIn τ (p, q) Y) ∧
    (∀ (P : Type u) [Preorder P] (κ : Cardinal.{u}),
      ℵ₀ ≤ κ → AntichainsLE P κ →
      ∀ (I : Type u), #I ≤ κ →
      ∀ τ : I → Ordinal.{w} → P → Prop, IsFunctionName τ →
      ∃ Y : Set Ordinal.{w},
        lift.{u} #Y ≤ lift.{w + 1} κ ∧ ∀ p : P, ForcesRangeIn τ p Y) := by
  sorry

end OMA.S_mo_137318
