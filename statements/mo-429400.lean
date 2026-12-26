import Mathlib

/-!
# Ramsey cardinals are completely Jonsson, and completely Jonsson cardinals are Jonsson

Source: https://mathoverflow.net/questions/429400
Credit: @Kay0k1

The post asks about the core model K under a proper class of completely Jonsson cardinals, and in its second
question when K has such a class. It ends with the definition and the remark that a completely Jonsson cardinal is
Jonsson and that a Ramsey cardinal is completely Jonsson.

The theorem proves both facts of that remark in ZFC, for the definition given in the post. Applied inside K, it answers a
part of the second question: it is enough that K has a proper class of Ramsey cardinals.

Conventions. Sets are elements of ZFSet and V_ o is the von Neumann hierarchy. A family A of subsets of U is stationary
when every function F from finite sequences of U to U has a member of A closed under it. The degenerate case in which
the union of a is empty is left out of the definition of completely Jonsson. Ramsey means that every
colouring of the finite subsets of kappa by two colours has a homogeneous set of size kappa. That Ramsey cardinals are
inaccessible is well known and is taken as a hypothesis; for the second implication kappa is assumed to be above aleph_1.
Scope: the core model, the forcing with stationary sets, and the absoluteness questions are not formalized.
-/

namespace OMA.S_mo_429400

open Cardinal ZFSet

universe u

/-- A family A of subsets of U is stationary: each F from finite sequences of U to U has a closed member of A. -/
def Stat (U : ZFSet.{u}) (A : Set ZFSet.{u}) : Prop :=
  ∀ F : List ZFSet.{u} → ZFSet.{u}, (∀ l, (∀ x ∈ l, x ∈ U) → F l ∈ U) →
    ∃ X ∈ A, X ⊆ U ∧ ∀ l, (∀ x ∈ l, x ∈ X) → F l ∈ X

/-- Completely Jonsson cardinals, as defined in the post. -/
def CompletelyJonsson (κ : Cardinal.{u}) : Prop :=
  ∀ a ∈ V_ κ.ord, (ZFSet.sUnion a).Nonempty → Stat (ZFSet.sUnion a) {X | X ∈ a} →
    Stat (V_ κ.ord) {X | X ∩ ZFSet.sUnion a ∈ a ∧ (X ∩ κ.ord.toZFSet).card = κ}

/-- Jonsson cardinals: every algebra on kappa has a proper subalgebra of size kappa. -/
def Jonsson (κ : Cardinal.{u}) : Prop :=
  ∀ f : List κ.ord.ToType → κ.ord.ToType,
    ∃ H : Set κ.ord.ToType, #H = κ ∧ H ≠ Set.univ ∧ ∀ l, (∀ x ∈ l, x ∈ H) → f l ∈ H

/-- Ramsey cardinals: colourings of the finite subsets by two colours have homogeneous sets of size kappa. -/
def Ramsey (κ : Cardinal.{u}) : Prop :=
  ∀ f : Finset κ.ord.ToType → Bool, ∃ H : Set κ.ord.ToType, #H = κ ∧
    ∀ s t : Finset κ.ord.ToType, ↑s ⊆ H → ↑t ⊆ H → s.card = t.card → f s = f t

theorem main :
    (∀ κ : Cardinal.{u}, κ.IsInaccessible → Ramsey κ → CompletelyJonsson κ) ∧
    (∀ κ : Cardinal.{u}, ℵ₁ < κ → CompletelyJonsson κ → Jonsson κ) := by
  sorry

end OMA.S_mo_429400
