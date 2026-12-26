import Mathlib

/-!
# Under the axiom of choice, hereditarily cardinal definable sets are hereditarily ordinal definable

Source: https://mathoverflow.net/questions/412853
Credit: @Kay0k1

The post asks whether HCD, the class of hereditarily cardinal definable sets, can accommodate all known large cardinal axioms,
including the choiceless ones, which HOD cannot satisfy because it has a definable wellorder.

main proves a necessary condition.  Let M be a transitive model of ZF in which the axiom of choice holds.  Then the
sets definable in M from cardinals are exactly the sets definable in M from ordinals, and HCD = HOD in M.

Consequence: HOD satisfies the axiom of choice, by a classical theorem.  So if the universe satisfies choice, then so does HCD, and
HCD has no Reinhardt cardinal, no Berkeley cardinal and no other large cardinal that refutes choice.  In particular the existence
of ordinary large cardinals in a model of ZFC never yields choiceless ones in its HCD.  An HCD with choiceless large
cardinals is possible only if choice fails in the universe.

Conventions.  A cardinal of M is a cardinal in the sense of Scott: the set of all sets in M of least rank among those
equinumerous in M with a given set.  This is the notion which makes sense without choice.  Dfn M K x says that x is the only solution in M of some
formula with parameters in K, evaluated in (M, membership); a formula uses finitely many entries of the assignment v.  For
transitive models of ZF this agrees with the usual definition of ordinal definable sets, by the reflection principle.
Choice M says that each set in M is equinumerous in M with an ordinal.

Scope: this answers the question negatively when choice holds in the universe.  Whether HCD can satisfy all choiceless
large cardinal axioms when choice fails in the universe is not decided here.  The theorem that HOD satisfies choice and the
agreement with the usual definition are classical and not formalized.
-/

namespace OMA.S_mo_412853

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

/-- c is the cardinal of a set a in M, in the sense of Scott. -/
def IsCard (M : Set ZFSet.{0}) (c : ZFSet.{0}) : Prop :=
  ∃ a ∈ M, ∀ z, z ∈ c ↔ z ∈ M ∧ Eqv M z a ∧ ∀ y ∈ M, Eqv M y a → z.rank ≤ y.rank

/-- x is a von Neumann ordinal. -/
def IsOrd (x : ZFSet.{0}) : Prop := ∃ a : Ordinal.{0}, x = a.toZFSet

/-- The axiom of choice in M: each set in M is equinumerous in M with an ordinal in M. -/
def Choice (M : Set ZFSet.{0}) : Prop := ∀ x ∈ M, ∃ k ∈ M, IsOrd k ∧ Eqv M x k

/-- x is definable in M from parameters in K. -/
def Dfn (M : Set ZFSet.{0}) (K : ZFSet.{0} → Prop) (x : ZFSet.{0}) : Prop :=
  x ∈ M ∧ ∃ p : Fm, ∃ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M ∧ K (v n)) ∧ ∀ y ∈ M, (Sat M p (cons y v) ↔ y = x)

/-- The sets that belong to a transitive class of sets definable in M from parameters in K. -/
def Hered (M : Set ZFSet.{0}) (K : ZFSet.{0} → Prop) : Set ZFSet.{0} :=
  {x | ∃ t : Set ZFSet.{0}, x ∈ t ∧ (∀ y ∈ t, ∀ z ∈ y, z ∈ t) ∧ ∀ y ∈ t, Dfn M K y}

/-- The hereditarily cardinal definable sets of M. -/
def HCD (M : Set ZFSet.{0}) : Set ZFSet.{0} := Hered M (IsCard M)

/-- The hereditarily ordinal definable sets of M. -/
def HOD (M : Set ZFSet.{0}) : Set ZFSet.{0} := Hered M IsOrd

theorem main :
    ∀ M : Set ZFSet.{0}, InnerZF M → Choice M →
      (∀ x, Dfn M (IsCard M) x ↔ Dfn M IsOrd x) ∧ HCD M = HOD M := by
  sorry

end OMA.S_mo_412853
