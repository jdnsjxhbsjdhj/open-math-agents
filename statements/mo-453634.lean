import Mathlib

/-!
# A model where Dependent Choice holds and choice from pairs fails

Source: https://mathoverflow.net/questions/453634
Credit: @Kay0k1

The post asks whether the failure of the full Axiom of Choice together with Countable Choice, or the
stronger Dependent Choice, can be obtained without the inaccessible cardinal used for Solovay's model.

The theorem constructs a Fraenkel-Mostowski permutation model with countable supports.  It satisfies all
the axioms of ZFA (Zermelo-Fraenkel set theory with a set of atoms), including the full Separation and
Replacement schemes for first-order formulas with parameters, and also Dependent Choice and Countable
Choice.  But some set of pairwise disjoint two-element sets has no choice set, so the Axiom of Choice
fails already for pairs.  No large cardinal hypothesis occurs in the statement, and regularity properties
of sets of reals, for which Solovay's model needs the inaccessible, play no role.

A model is a type M with a membership relation E and a predicate At for the atoms.  Formulas are given by
the inductive type Fm, with variables named by natural numbers.
Scope: this is a model of ZFA, not of ZF.  The transfer to ZF by the Jech-Sochor embedding theorem or by
forcing is classical and is not formalized.
-/

namespace OMA.S_mo_453634

/-- First-order formulas in the language with membership, equality and a predicate for atoms. -/
inductive Fm : Type
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | atom (i : ℕ)
  | neg (p : Fm)
  | and (p q : Fm)
  | all (i : ℕ) (p : Fm)

section
variable {M : Type 1} (E : M → M → Prop) (At : M → Prop)

/-- Satisfaction of a formula under an assignment. -/
def Sat : Fm → (ℕ → M) → Prop
  | .mem i j, v => E (v i) (v j)
  | .eq i j, v => v i = v j
  | .atom i, v => At (v i)
  | .neg p, v => ¬ Sat p v
  | .and p q, v => Sat p v ∧ Sat q v
  | .all i p, v => ∀ x, Sat p (Function.update v i x)

/-- e is the empty set. -/
def IsEmp (e : M) : Prop := ¬ At e ∧ ∀ z, ¬ E z e

/-- y is the union of x and the singleton of x. -/
def IsSucc (y x : M) : Prop := ∀ w, E w y ↔ E w x ∨ w = x

/-- w contains the empty set and is closed under successors. -/
def IsInd (w : M) : Prop :=
  (∃ e, IsEmp E At e ∧ E e w) ∧ ∀ x, E x w → ∃ y, IsSucc E y x ∧ E y w

/-- w is the set of natural numbers. -/
def IsOmega (w : M) : Prop := IsInd E At w ∧ ∀ w', IsInd E At w' → ∀ x, E x w → E x w'

/-- z is the set with elements x and y. -/
def IsUpair (z x y : M) : Prop := ∀ w, E w z ↔ w = x ∨ w = y

/-- p is the Kuratowski ordered pair (x, y). -/
def IsPair (p x y : M) : Prop := ∃ s d, IsUpair E s x x ∧ IsUpair E d x y ∧ IsUpair E p s d

/-- The pair (x, y) belongs to r. -/
def App (r x y : M) : Prop := ∃ p, IsPair E p x y ∧ E p r

/-- The axioms of ZFA. -/
structure IsZFA : Prop where
  atoms : ∀ a, At a → ∀ x, ¬ E x a
  atomSet : ∃ a, ∀ x, E x a ↔ At x
  ext : ∀ x y, ¬ At x → ¬ At y → (∀ z, E z x ↔ E z y) → x = y
  pairing : ∀ x y, ∃ z, IsUpair E z x y
  union : ∀ x, ∃ u, ¬ At u ∧ ∀ w, E w u ↔ ∃ y, E y x ∧ E w y
  power : ∀ x, ∃ p, ¬ At p ∧ ∀ w, E w p ↔ ¬ At w ∧ ∀ z, E z w → E z x
  infinity : ∃ w, IsInd E At w
  foundation : ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z x → ¬ E z y
  separation : ∀ (p : Fm) (v : ℕ → M) (x : M),
    ∃ y, ¬ At y ∧ ∀ z, E z y ↔ E z x ∧ Sat E At p (Function.update v 0 z)
  replacement : ∀ (p : Fm) (v : ℕ → M) (x : M),
    (∀ z, E z x → ∃! w, Sat E At p (Function.update (Function.update v 0 z) 1 w)) →
    ∃ y, ¬ At y ∧ ∀ w, E w y ↔
      ∃ z, E z x ∧ Sat E At p (Function.update (Function.update v 0 z) 1 w)

/-- Dependent Choice: a relation r with r-successors in a nonempty set a has an r-chain f, a function
from the natural numbers to a. -/
def DC : Prop :=
  ∀ a r, (∃ x, E x a) → (∀ x, E x a → ∃ y, E y a ∧ App E r x y) →
    ∃ w f, IsOmega E At w ∧ (∀ n, E n w → ∃! x, App E f n x) ∧
      (∀ n x, App E f n x → E n w ∧ E x a) ∧
      ∀ n m x y, E n w → IsSucc E m n → App E f n x → App E f m y → App E r x y

/-- Countable Choice: a function F on the natural numbers with nonempty values has a choice function. -/
def CountableChoice : Prop :=
  ∀ w F, IsOmega E At w → (∀ n, E n w → ∃! X, App E F n X) →
    (∀ n X, E n w → App E F n X → ∃ x, E x X) →
    ∃ g, (∀ n, E n w → ∃! x, App E g n x) ∧
      ∀ n X x, E n w → App E F n X → App E g n x → E x X

/-- The Axiom of Choice: every set of nonempty pairwise disjoint sets has a choice set.  Here only for
families P of two-element sets. -/
def ChoiceForPairs : Prop :=
  ∀ P, (∀ p, E p P → ∃ x y, x ≠ y ∧ IsUpair E p x y) →
    (∀ p q z, E p P → E q P → E z p → E z q → p = q) →
    ∃ C, ∀ p, E p P → ∃! x, E x C ∧ E x p

end

theorem main : ∃ (M : Type 1) (E : M → M → Prop) (At : M → Prop),
    IsZFA E At ∧ DC E At ∧ CountableChoice E At ∧ ¬ ChoiceForPairs E := by
  sorry

end OMA.S_mo_453634
