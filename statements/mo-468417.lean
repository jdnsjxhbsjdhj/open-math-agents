import Mathlib

/-!
# If the satisfaction relation of L(P(Ord)) is definable in the universe, then the axiom of choice fails

Source: https://mathoverflow.net/questions/468417
Credit: @Kay0k1

The post asks if it is consistent with ZF that the satisfaction relation of L(P(Ord)) is definable by a Delta_2 formula, and
more generally the satisfaction relation of L(P^alpha(Ord)) for every ordinal alpha.  main gives necessary conditions on a model.

Let M be a transitive model of ZF and K a transitive model of ZF contained in M.

1. If the satisfaction relation of K is definable over M, by any formula with a parameter, then K is not M.  For
   K = L(P^alpha(Ord)) computed in M: in a model for the general question no axiom V = L(P^alpha(Ord)) holds.
2. If K contains every set of ordinals of M and choice holds in M, then K = M.
3. So if K contains every set of ordinals of M, for instance if K = L(P(Ord)) computed in M, and the satisfaction relation of K is definable
   over M, then the axiom of choice fails in M.

Conventions.  Formulas are coded by arbitrary sets, and only satisfaction with one value x for all the free variables is
considered.  This is weaker than the definability of the full satisfaction relation, so main covers all the usual versions,
in particular the Delta_2 definition of the post.  Finitely many parameters can be coded by one.

Scope: this does not decide if a model of ZF as in the post exists; it shows that such a model must violate choice, and that the
passage from L(Ord^alpha) in ZFC to L(P^alpha(Ord)) in the post requires giving up choice.
-/

namespace OMA.S_mo_468417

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

/-- a and b are equinumerous in M: some relation f in M is one-to-one, and it relates each member of a to a member of b and
each member of b to a member of a. -/
def Eqv (M : Set ZFSet.{0}) (a b : ZFSet.{0}) : Prop :=
  ∃ f ∈ M, (∀ x ∈ a, ∃ y ∈ b, ZFSet.pair x y ∈ f) ∧ (∀ y ∈ b, ∃ x ∈ a, ZFSet.pair x y ∈ f) ∧
    ∀ x y x' y', ZFSet.pair x y ∈ f → ZFSet.pair x' y' ∈ f → (x = x' ↔ y = y')

/-- x is a von Neumann ordinal. -/
def IsOrd (x : ZFSet.{0}) : Prop := ∃ a : Ordinal.{0}, x = a.toZFSet

/-- The axiom of choice in M: each set in M is equinumerous in M with an ordinal in M. -/
def Choice (M : Set ZFSet.{0}) : Prop := ∀ x ∈ M, ∃ k ∈ M, IsOrd k ∧ Eqv M x k

/-- The satisfaction relation of K is definable over M: for some coding c of formulas by sets, some formula q and some
parameter a, the formula q with parameter a defines in M the relation `the formula coded by e holds in K when all its free
variables have the value x'. -/
def SatDef (M K : Set ZFSet.{0}) : Prop :=
  ∃ c : Fm → ZFSet.{0}, (∀ p, c p ∈ M) ∧ ∃ q : Fm, ∃ a ∈ M,
    ∀ p : Fm, ∀ x ∈ K, (Sat M q (cons (c p) (cons x fun _ => a)) ↔ Sat K p fun _ => x)

theorem main :
    ∀ M K : Set ZFSet.{0}, InnerZF M → InnerZF K → K ⊆ M →
      (SatDef M K → K ≠ M) ∧
      ((∀ x ∈ M, (∀ y ∈ x, IsOrd y) → x ∈ K) →
        (Choice M → K = M) ∧ (SatDef M K → ¬ Choice M)) := by
  sorry

end OMA.S_mo_468417
