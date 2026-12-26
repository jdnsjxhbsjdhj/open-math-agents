import Mathlib

/-!
# The covering criterion of Bukovský, for Boolean valued names

Source: https://mathoverflow.net/questions/514115
Credit: @Kay0k1

The theorem of Bukovský quoted in the post says that N is a κ-c.c. generic extension of M if and only if each function f of N, with domain
in M and values in M, is covered by a function g of M with fewer than κ values at each point.  The post asks why this does not answer the
problem of Shelah.  main treats the forcing side of the criterion, for a complete Boolean algebra B in the place of M ⊆ N, and shows how
much the criterion sees.

A name of a function from I to J is a family f i j of elements of B, the truth values of f(i) = j.
1. All names of functions are covered below κ if and only if B has the κ-c.c.  So the criterion is the chain condition, written in the
   extension.
2. Each complete Boolean algebra satisfies the criterion for κ = |B|^+.  So the clause that some κ works says only that the extension is
   given by a set.
3. No κ works for all complete Boolean algebras: for the power set of J the criterion holds at κ if and only if |J| < κ.
4. The criterion passes to complete subalgebras, that is, to intermediate extensions.
5. If the criterion holds at a regular κ, then no name is a map from a set with fewer than κ elements onto a set with at least κ elements.
   So an extension which collapses κ is not covered at κ.
-/

namespace OMA.S_mo_514115

open Cardinal

universe u

/-- The family f i j of truth values is a name of a function from I to J. -/
def IsName {B : Type u} [CompleteBooleanAlgebra B] {I J : Type u} (f : I → J → B) : Prop :=
  (∀ i j k, j ≠ k → f i j ⊓ f i k = ⊥) ∧ ∀ i, ⨆ j, f i j = ⊤

/-- The criterion: for each name f of a function there is a map g of the ground model with |g i| < κ such that f i ∈ g i for all i holds
with truth value 1. -/
def Covers (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ (I J : Type u) (f : I → J → B), IsName f →
    ∃ g : I → Set J, (∀ i, #(g i) < κ) ∧ ⨅ i, ⨆ j ∈ g i, f i j = ⊤

/-- The κ-chain condition. -/
def ChainCondition (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : Prop :=
  ∀ A : Set B, (∀ a ∈ A, a ≠ ⊥) → A.PairwiseDisjoint id → #A < κ

theorem main :
    (∀ (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B], Covers κ B ↔ ChainCondition κ B) ∧
    (∀ (B : Type u) [CompleteBooleanAlgebra B], Covers (Order.succ #B) B) ∧
    (∀ (κ : Cardinal.{u}) (J : Type u), Covers κ (Set J) ↔ #J < κ) ∧
    (∀ (κ : Cardinal.{u}) (A B : Type u) [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B] (h : CompleteLatticeHom A B),
      Function.Injective h → Covers κ B → Covers κ A) ∧
    (∀ (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] [Nontrivial B], κ.IsRegular → Covers κ B →
      ∀ (I J : Type u) (f : I → J → B), IsName f → #I < κ → κ ≤ #J → ¬ ∀ j, ⨆ i, f i j = ⊤) := by
  sorry

end OMA.S_mo_514115
