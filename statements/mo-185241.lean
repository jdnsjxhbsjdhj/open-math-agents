import Mathlib

/-!
# Countable choice in L(R*_G) makes the singular cardinal regular in every inner model

Source: https://mathoverflow.net/questions/185241
Credit: @Kay0k1

Let lam be a singular strong limit cardinal, G a generic filter for the Levy collapse Col(omega, below lam), and R*_G the
set of all reals that belong to the extension by a proper initial segment of G.  The post asks for the consistency strength
of countable choice in L(R*_G).

main gives a lower bound.  Let N be a transitive model of ZF in which countable choice holds, and let lam be an ordinal of N
that is not countable in N although each smaller ordinal is.  The model N = L(R*_G) has this property: each ordinal below
lam is made countable by a real in R*_G, and lam is a cardinal in each of the extensions by initial segments of G.

1. lam is regular in N, and so in every transitive K contained in N, for instance in L.
2. Covering fails at lam for every such K: if X is an unbounded subset of lam, in N or not, then no set Y in K with
   X contained in Y and Y contained in lam is an image, in K, of an ordinal below lam.

Consequence.  In the ground model V the cardinal lam is singular, so V has an unbounded subset X of lam of size below lam.
By item 2 with K = L no set in L that covers X has size below lam.  Jensen's covering theorem then says that zero sharp
exists.  So the statement in the post is not consistent relative to ZFC alone: it implies that zero sharp exists.

Conventions.  A function is a set of ordered pairs.  CC N is the axiom of countable choice in N.  FnOn f says that f is
single-valued.  Img N Y a says that some function in N maps a subset of a onto a superset of Y; Y is countable in N when a is omega.

Scope: Jensen's theorem and the listed properties of L(R*_G) are classical and not formalized.  The exact consistency
strength is not determined.
-/

namespace OMA.S_mo_185241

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

/-- f is single-valued. -/
def FnOn (f : ZFSet.{0}) : Prop := ∀ x y y', ZFSet.pair x y ∈ f → ZFSet.pair x y' ∈ f → y = y'

/-- Some function in N maps a subset of a onto a superset of Y. -/
def Img (N : Set ZFSet.{0}) (Y a : ZFSet.{0}) : Prop :=
  ∃ f ∈ N, FnOn f ∧ ∀ y ∈ Y, ∃ x ∈ a, ZFSet.pair x y ∈ f

/-- Countable choice in N: a relation in N that relates each natural number to something contains a function in N that is
defined at each natural number. -/
def CC (N : Set ZFSet.{0}) : Prop :=
  ∀ A ∈ N, (∀ n ∈ Ordinal.omega0.toZFSet, ∃ y, ZFSet.pair n y ∈ A) →
    ∃ f ∈ N, FnOn f ∧ f ⊆ A ∧ ∀ n ∈ Ordinal.omega0.toZFSet, ∃ y, ZFSet.pair n y ∈ f

/-- X is an unbounded subset of the ordinal l. -/
def Unbdd (X : ZFSet.{0}) (l : Ordinal.{0}) : Prop :=
  X ⊆ l.toZFSet ∧ ∀ a < l, ∃ b < l, a < b ∧ b.toZFSet ∈ X

theorem main :
    ∀ (N : Set ZFSet.{0}) (l : Ordinal.{0}), InnerZF N → CC N → l.toZFSet ∈ N →
      (∀ a < l, Img N a.toZFSet Ordinal.omega0.toZFSet) → ¬ Img N l.toZFSet Ordinal.omega0.toZFSet →
      ∀ K : Set ZFSet.{0}, InnerZF K → K ⊆ N →
        -- lam is regular in K
        (∀ a < l, ¬ ∃ f ∈ K, FnOn f ∧ ∃ X, Unbdd X l ∧ ∀ y ∈ X, ∃ x ∈ a.toZFSet, ZFSet.pair x y ∈ f) ∧
        -- no unbounded subset of lam is covered by a set in K that is small in K
        ∀ X, Unbdd X l → ∀ Y ∈ K, X ⊆ Y → Y ⊆ l.toZFSet → ∀ a < l, ¬ Img K Y a.toZFSet := by
  sorry

end OMA.S_mo_185241
