import Mathlib

/-!
# Not every subset of V_(lambda+1) can be an Icarus set

Source: https://mathoverflow.net/questions/420386
Credit: @Kay0k1

A set X, subset of V_(lambda+1), is an Icarus set if there is an elementary embedding of L(X, V_(lambda+1)) to itself
with critical point below lambda.  The post looks for a strongest Icarus axiom and asks, in its last bullet,
whether it is consistent that all subsets of V_(lambda+1) can be used, and how this differs from the Kunen
inconsistency.

main shows in ZFC that this is inconsistent, by the argument behind the Kunen inconsistency.  Let lambda be an uncountable strong limit
cardinal of cofinality omega, as it always is in this context.  Then there is one fixed set Y of subsets of V_lambda
such that
1. Y belongs to no transitive class M which contains V_(lambda+1) and has an elementary embedding to itself
   fixing lambda and moving an ordinal below lambda;
2. so Y is not an Icarus set, and Y is not in L(X, V_(lambda+1)) for any Icarus set X.  In particular the
   largest conceivable axiom, an X with every subset of V_(lambda+1) in L(X, V_(lambda+1)), is inconsistent;
3. the universe has no such embedding, which is the theorem of Kunen.
The set Y codes an omega-Jonsson function for lambda, which exists by the axiom of choice.  So an Icarus set X
must avoid such codes: no omega-Jonsson function coded in this way lies in L(X, V_(lambda+1)).

Conventions.  Formulas in the language of membership are a data type, quantifiers range over the class M, and
elementarity is required for all formulas with parameters.  IsEmb is weaker than the usual definition, as M is any
transitive class containing V_(lambda+1), so the negative results also hold for L(X, V_(lambda+1)).
Scope: which Icarus axiom has the greatest consistency strength is not decided.
-/

namespace OMA.S_mo_420386

open Cardinal ZFSet

universe u

/-- Formulas in the language of membership. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (i : ℕ) (p : Fm) : Fm

/-- Satisfaction in the class M with membership. -/
def Sat (M : Set ZFSet.{u}) : (ℕ → ZFSet.{u}) → Fm → Prop
  | s, .mem i j => s i ∈ s j
  | s, .eq i j => s i = s j
  | s, .neg p => ¬ Sat M s p
  | s, .and p q => Sat M s p ∧ Sat M s q
  | s, .all i p => ∀ x ∈ M, Sat M (Function.update s i x) p

/-- M is a transitive class containing V_(l+1), and j is an elementary embedding of M to itself which
fixes l and moves an ordinal below l. -/
structure IsEmb (l : Ordinal.{u}) (M : Set ZFSet.{u}) (j : ZFSet.{u} → ZFSet.{u}) : Prop where
  transitive : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  contains : ∀ x, x ⊆ V_ l → x ∈ M
  maps : ∀ x ∈ M, j x ∈ M
  elementary : ∀ (p : Fm) (s : ℕ → ZFSet.{u}), (∀ i, s i ∈ M) → (Sat M s p ↔ Sat M (fun i => j (s i)) p)
  fixes : j l.toZFSet = l.toZFSet
  moves : ∃ a < l, j a.toZFSet ≠ a.toZFSet

/-- X belongs to a transitive class containing V_(l+1) with an embedding as above.  Each Icarus set has
this property, by the class L(X, V_(l+1)). -/
def Icarus (l : Ordinal.{u}) (X : ZFSet.{u}) : Prop := ∃ M j, IsEmb l M j ∧ X ∈ M

theorem main : ∀ l : Cardinal.{u}, ℵ₀ < l → l.IsStrongLimit → l.ord.cof = ℵ₀ →
    -- one family Y of subsets of V_l avoids all models with an embedding
    (∃ Y : ZFSet.{u}, (∀ y ∈ Y, y ⊆ V_ l.ord) ∧ ¬ Icarus l.ord Y ∧
      ∀ M j, IsEmb l.ord M j → Y ∉ M) ∧
    -- hence not every subset of V_(l+1) is an Icarus set
    (¬ ∀ X : ZFSet.{u}, X ⊆ V_ (l.ord + 1) → Icarus l.ord X) ∧
    -- no model with an embedding contains all subsets of V_(l+1)
    (∀ M j, IsEmb l.ord M j → ¬ ∀ X : ZFSet.{u}, X ⊆ V_ (l.ord + 1) → X ∈ M) ∧
    -- and the universe has no embedding
    ¬ ∃ j, IsEmb l.ord Set.univ j := by
  sorry

end OMA.S_mo_420386
