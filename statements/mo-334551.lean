import Mathlib

/-!
Source: https://mathoverflow.net/questions/334551
Credit: @Kay0k1

Syntactic cut admissibility and consistency for a finitary one-sided sequent calculus of classical propositional logic in negation normal form: a cut on any formula can be removed from cut-free derivations (by induction on the cut formula with inversion, no infinitary rule, no semantics), and the empty sequent is underivable. This is the propositional skeleton of the Gentzen argument only; quantifiers, induction rules and the ordinal assignment up to epsilon zero needed for arithmetic are not formalized.
-/

namespace OMA.S_mo_334551

/-- Propositional formulas in negation normal form. -/
inductive F : Type
  | atom : ℕ → F
  | natom : ℕ → F
  | conj : F → F → F
  | disj : F → F → F

/-- De Morgan negation. -/
def neg : F → F
  | F.atom p => F.natom p
  | F.natom p => F.atom p
  | F.conj A B => F.disj (neg A) (neg B)
  | F.disj A B => F.conj (neg A) (neg B)

/-- Cut-free one-sided sequent calculus with finitary rules only. -/
inductive D : List F → Prop
  | init (Γ : List F) (p : ℕ) : F.atom p ∈ Γ → F.natom p ∈ Γ → D Γ
  | conj (Γ : List F) (A B : F) : F.conj A B ∈ Γ → D (A :: Γ) → D (B :: Γ) → D Γ
  | disj (Γ : List F) (A B : F) : F.disj A B ∈ Γ → D (A :: B :: Γ) → D Γ

theorem main :
  (∀ (A : F) (Γ : List F), D (A :: Γ) → D (neg A :: Γ) → D Γ) ∧ ¬ D [] := by
  sorry

end OMA.S_mo_334551
