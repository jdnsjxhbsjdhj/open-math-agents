import Mathlib

/-!
# Scott's argument for the models L[r, A]: ultrapowers that respect A do not move the least measurable cardinal

Source: https://mathoverflow.net/questions/430682
Credit: @Kay0k1

For a logic whose satisfaction relation is coded by a class A and for a real r the post considers the inner model M = L[r, A], and
asks if it is consistent that, for some good logic and all sufficiently complex r, M satisfies `there is a measurable cardinal'.
main gives a necessary condition, by the method of Scott's theorem that L has no measurable cardinal.

Let j be an elementary embedding of M = L[r, A] into a transitive inner model N of ZF contained in M, with r in N, such
that each member of N is a subset of some j(x).  The ultrapower of M by a measure in M is of this kind.  Suppose that j respects A:
the image of the intersection of A and x is the intersection of A and j(x), for each x in M.  Then N = M, and j does not move the least measurable cardinal of M.

But the ultrapower of M by a measure on its least measurable cardinal moves this cardinal.  So if M has a measurable cardinal, then
this ultrapower does not respect A: there is a set x in M such that the ultrapower and the universe disagree about the
satisfaction relation of the logic on j(x).  In particular a good logic as in the post must have a satisfaction relation that is not
absolute for ultrapowers of M by its own measures.

Conventions.  Inner A r K says that K is a transitive class model of ZF that contains all ordinals and the set r, and is
amenable to A: the intersection of A with each member of K is a member of K.  L A r is the smallest such class, which is the usual model L[r, A].
Elementarity is for formulas of the language of set theory.  Meas M k: in M there is a k-complete nonprincipal ultrafilter on the uncountable ordinal k.

Scope: the question whether a good logic with a measurable cardinal in its models exists is not decided.  That the ultrapower has the listed
properties and moves its critical point is classical and not formalized.
-/

namespace OMA.S_mo_430682

/-- Formulas of the language of set theory in de Bruijn style: all binds the variable 0. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm

/-- The assignment v shifted by one, with the value x for the variable 0. -/
def cons (x : ZFSet.{0}) (v : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => x
  | n + 1 => v n

/-- Satisfaction in the structure (M, membership). -/
def Sat (M : Set ZFSet.{0}) : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .neg p, v => ¬ Sat M p v
  | .and p q, v => Sat M p v ∧ Sat M q v
  | .all p, v => ∀ x ∈ M, Sat M p (cons x v)

/-- M is a transitive model of ZF. -/
structure InnerZF (M : Set ZFSet.{0}) : Prop where
  trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  omega : Ordinal.omega0.toZFSet ∈ M
  pair : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M
  union : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  power : ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ⊆ x → z ∈ y
  sep : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → ∀ a ∈ M,
    ∃ b ∈ M, ∀ x, x ∈ b ↔ x ∈ a ∧ Sat M p (cons x v)
  coll : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → ∀ a ∈ M,
    (∀ x ∈ a, ∃ y ∈ M, Sat M p (cons y (cons x v))) →
    ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, Sat M p (cons y (cons x v))

/-- x is a von Neumann ordinal. -/
def IsOrd (x : ZFSet.{0}) : Prop := ∃ a : Ordinal.{0}, x = a.toZFSet

/-- K is an inner model of ZF that contains r and is amenable to the class A. -/
structure Inner (A : Set ZFSet.{0}) (r : ZFSet.{0}) (K : Set ZFSet.{0}) : Prop where
  zf : InnerZF K
  ord : ∀ a : Ordinal.{0}, a.toZFSet ∈ K
  real : r ∈ K
  amen : ∀ x ∈ K, ∃ y ∈ K, ∀ z, z ∈ y ↔ z ∈ x ∧ z ∈ A

/-- The model L[r, A]: the smallest inner model of ZF that contains r and is amenable to A. -/
def L (A : Set ZFSet.{0}) (r : ZFSet.{0}) : Set ZFSet.{0} := {x | ∀ K, Inner A r K → x ∈ K}

/-- k is a measurable cardinal in M. -/
def Meas (M : Set ZFSet.{0}) (k : ZFSet.{0}) : Prop :=
  IsOrd k ∧ Ordinal.omega0.toZFSet ∈ k ∧ ∃ U ∈ M,
    -- U is an ultrafilter on k
    (∀ X ∈ U, X ⊆ k) ∧
    (∀ X ∈ M, X ⊆ k → (X ∈ U ↔ ¬ ∃ Y ∈ U, ∀ a ∈ k, (a ∈ Y ↔ ¬ a ∈ X))) ∧
    (∀ X ∈ U, ∀ Y ∈ M, X ⊆ Y → Y ⊆ k → Y ∈ U) ∧
    -- U is nonprincipal
    (∀ a ∈ k, ∀ X ∈ U, ∃ b ∈ X, ¬ b = a) ∧
    -- U is k-complete
    ∀ b ∈ k, ∀ f ∈ M, (∀ i ∈ b, ∃ X ∈ U, ∀ a ∈ X, ZFSet.pair i a ∈ f) → ∃ X ∈ U, ∀ a ∈ X, ∀ i ∈ b, ZFSet.pair i a ∈ f

/-- k is the least measurable cardinal of M. -/
def LeastMeas (M : Set ZFSet.{0}) (k : ZFSet.{0}) : Prop := k ∈ M ∧ Meas M k ∧ ∀ b ∈ k, ¬ Meas M b

/-- j is an elementary embedding of M into N, cofinal in N, that respects the class A. -/
structure Emb (A M N : Set ZFSet.{0}) (j : ZFSet.{0} → ZFSet.{0}) : Prop where
  maps : ∀ x ∈ M, j x ∈ N
  elem : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (Sat M p v ↔ Sat N p fun n => j (v n))
  cofinal : ∀ y ∈ N, ∃ x ∈ M, y ⊆ j x
  resp : ∀ x ∈ M, ∀ b ∈ M, (∀ z, z ∈ b ↔ z ∈ x ∧ z ∈ A) → ∀ z, z ∈ j b ↔ z ∈ j x ∧ z ∈ A

theorem main :
    ∀ (A : Set ZFSet.{0}) (r : ZFSet.{0}) (N : Set ZFSet.{0}) (j : ZFSet.{0} → ZFSet.{0}),
      InnerZF N → (∀ a : Ordinal.{0}, a.toZFSet ∈ N) → r ∈ N → N ⊆ L A r → Emb A (L A r) N j →
      N = L A r ∧ ∀ k, LeastMeas (L A r) k → j k = k := by
  sorry

end OMA.S_mo_430682
