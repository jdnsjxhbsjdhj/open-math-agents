import Mathlib

/-!
# Naive set theory in three-valued paraconsistent logic: a nontrivial model in which every pure membership sentence holds together with its negation

Source: https://mathoverflow.net/questions/134427
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question concerns a paraconsistent set theory (PST) in which the continuum hypothesis CH
is said to be disproved, and asks (1) whether PST can be written in the first order language
of ZF with a different underlying logic, and (2) whether the negation of CH is a theorem of
PST while CH is not.

Scope. This file does not treat the deductive system of any particular author and does not
decide which sentences are derivable there. It formalises the first order language of ZF
(membership, identity, negation, conjunction, disjunction, a conditional, both quantifiers)
with the three truth values of the logic of paradox LP (false only, both, true only; a value
is designated when it is not false only), where the conditional is the detachable RM3
conditional and the material conditional is derived from negation and disjunction. Then main
exhibits one interpretation in which

* every instance of naive comprehension stated with the material biconditional is designated,
  for every formula at all (so in particular whenever the bound set variable is not free in
  the formula);
* every instance of naive comprehension stated with the RM3 biconditional is designated, for
  every formula of the pure membership language;
* extensionality is designated, in the material form and in the RM3 form;
* the sentence saying that there are two distinct objects is not designated, so the
  interpretation is not trivial;
* every formula of the pure membership language takes the value both, so it is designated
  together with its negation.

Reading for the question. Part (1) is answered positively for this semantic version of PST:
the language is literally that of ZF. For part (2), any sentence expressing CH in the pure
membership language (identity being an abbreviation for coextensionality) is true in this
nontrivial model of naive set theory together with its negation. Hence, for a theory that is
sound for such three-valued interpretations, a derivation of the negation of CH gives no
ground for concluding that CH is underivable. Whether CH is derivable in a given PST is not
decided here.
-/

namespace OMA.S_mo_134427

/-- The three truth values: false only, both true and false, true only. -/
inductive TV where
  | f : TV
  | b : TV
  | t : TV
  deriving DecidableEq

namespace TV

/-- A value is designated when it is at least true: both, or true only. -/
def Designated (v : TV) : Prop := v ≠ f

/-- Negation swaps true only and false only and fixes both. -/
def neg : TV → TV
  | f => t
  | b => b
  | t => f

/-- Conjunction is the minimum for the order f < b < t. -/
def conj : TV → TV → TV
  | t, v => v
  | b, f => f
  | b, _ => b
  | f, _ => f

/-- Disjunction is the maximum for the order f < b < t. -/
def disj : TV → TV → TV
  | f, v => v
  | b, t => t
  | b, _ => b
  | t, _ => t

/-- The RM3 conditional: negation or consequent when the antecedent is below or equal to
the consequent, false only otherwise. It satisfies detachment for designated values. -/
def arrow : TV → TV → TV
  | f, _ => t
  | b, f => f
  | b, b => b
  | b, t => t
  | t, t => t
  | t, _ => f

open Classical in
/-- Greatest lower bound of a family of values: the value of a universal quantifier. -/
noncomputable def glb {D : Type} (F : D → TV) : TV :=
  if ∃ d, F d = f then f else if ∃ d, F d = b then b else t

open Classical in
/-- Least upper bound of a family of values: the value of an existential quantifier. -/
noncomputable def lub {D : Type} (F : D → TV) : TV :=
  if ∃ d, F d = t then t else if ∃ d, F d = b then b else f

end TV

/-- Formulas of the first order language of ZF, with variables indexed by natural numbers:
membership, identity, negation, conjunction, disjunction, the RM3 conditional, and the two
quantifiers binding the variable with the given index. -/
inductive Fm where
  | mem : ℕ → ℕ → Fm
  | eq : ℕ → ℕ → Fm
  | neg : Fm → Fm
  | conj : Fm → Fm → Fm
  | disj : Fm → Fm → Fm
  | arrow : Fm → Fm → Fm
  | all : ℕ → Fm → Fm
  | ex : ℕ → Fm → Fm

namespace Fm

/-- The material conditional: not p, or q. -/
def mimp (p q : Fm) : Fm := disj (neg p) q

/-- The material biconditional. -/
def miff (p q : Fm) : Fm := conj (mimp p q) (mimp q p)

/-- The RM3 biconditional. -/
def riff (p q : Fm) : Fm := conj (arrow p q) (arrow q p)

end Fm

/-- Formulas of the pure membership language: identity does not occur. -/
def IdFree : Fm → Prop
  | .mem _ _ => True
  | .eq _ _ => False
  | .neg p => IdFree p
  | .conj p q => IdFree p ∧ IdFree q
  | .disj p q => IdFree p ∧ IdFree q
  | .arrow p q => IdFree p ∧ IdFree q
  | .all _ p => IdFree p
  | .ex _ p => IdFree p

/-- A three-valued interpretation: a domain and a three-valued membership relation.
Identity is interpreted classically, as real identity of objects. -/
structure Interp where
  D : Type
  E : D → D → TV

open Classical in
/-- The value of a formula under an assignment of objects to the variables. -/
noncomputable def eval (M : Interp) : Fm → (ℕ → M.D) → TV
  | .mem i j, s => M.E (s i) (s j)
  | .eq i j, s => if s i = s j then TV.t else TV.f
  | .neg p, s => (eval M p s).neg
  | .conj p q, s => (eval M p s).conj (eval M q s)
  | .disj p q, s => (eval M p s).disj (eval M q s)
  | .arrow p q, s => (eval M p s).arrow (eval M q s)
  | .all i p, s => TV.glb (fun d => eval M p (Function.update s i d))
  | .ex i p, s => TV.lub (fun d => eval M p (Function.update s i d))

/-- Naive comprehension for the formula p, with the material biconditional: there is a set
(variable y) whose members (variable x) are exactly the objects satisfying p. -/
def comprM (x y : ℕ) (p : Fm) : Fm := .ex y (.all x (Fm.miff (.mem x y) p))

/-- Naive comprehension for the formula p, with the RM3 biconditional. -/
def comprR (x y : ℕ) (p : Fm) : Fm := .ex y (.all x (Fm.riff (.mem x y) p))

/-- Extensionality with material connectives: sets with the same members are identical. -/
def extM : Fm :=
  .all 0 (.all 1 (Fm.mimp (.all 2 (Fm.miff (.mem 2 0) (.mem 2 1))) (.eq 0 1)))

/-- Extensionality with the RM3 conditional. -/
def extR : Fm :=
  .all 0 (.all 1 (.arrow (.all 2 (Fm.riff (.mem 2 0) (.mem 2 1))) (.eq 0 1)))

/-- The sentence saying that there are two distinct objects. -/
def twoObjects : Fm := .ex 0 (.ex 1 (.neg (.eq 0 1)))

theorem main :
    ∃ M : Interp,
      (∀ (s : ℕ → M.D) (x y : ℕ) (p : Fm), (eval M (comprM x y p) s).Designated) ∧
      (∀ (s : ℕ → M.D) (x y : ℕ) (p : Fm), IdFree p →
        (eval M (comprR x y p) s).Designated) ∧
      (∀ s : ℕ → M.D, (eval M extM s).Designated ∧ (eval M extR s).Designated) ∧
      (∀ s : ℕ → M.D, ¬ (eval M twoObjects s).Designated) ∧
      (∀ (s : ℕ → M.D) (p : Fm), IdFree p →
        eval M p s = TV.b ∧ (eval M p s).Designated ∧ (eval M (.neg p) s).Designated) := by
  sorry

end OMA.S_mo_134427
