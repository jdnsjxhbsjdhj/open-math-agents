import Mathlib

/-!
# Giving omega_3 cofinality omega_1 while preserving omega_2 must collapse omega_4

Source: https://mathoverflow.net/questions/465954
Credit: @Kay0k1

The post asks whether some forcing can give omega_3 cofinality omega_1 while preserving omega_2, a version of Namba
forcing one cardinal up.

main proves an obstruction, stated for an arbitrary transitive model M of ZFC inside the universe of sets, for example the
ground model inside a generic extension.
1. Let l be a regular cardinal of M and t the successor cardinal of l in M.  If, in the universe, the cofinality of l
   is uncountable and smaller than the cofinality of the cardinality of l, then t has the same cardinality as l.
2. Let l and t be the omega_3 and the omega_4 of M, where the omega_2 of M is the true omega_2.  If l has cofinality
   omega_1 in the universe, then t has cardinality aleph_2.

So a forcing as in the post must collapse omega_4 to omega_2 as well.  In particular it cannot preserve omega_4, it does not
have the omega_4-chain condition, and it has no dense subset of size at most omega_3.

Conventions.  Sat M p v is satisfaction in the structure (M, membership), with quantifiers bounded by M, and InnerZFC lists
the axioms of ZFC for a transitive class or set M, with the schemes of Separation and Collection for all formulas and
parameters.  Ordinals are identified with von Neumann ordinals.  FnIn M n F says that the restriction of F to n is a member of M.
Scope: whether such a forcing consistently exists (it would collapse omega_4) is not decided here.  The result is a case of
a theorem of Shelah on cofinalities of collapsed successor cardinals.
-/

namespace OMA.S_mo_465954

open Cardinal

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

/-- M is a transitive model of ZFC. -/
structure InnerZFC (M : Set ZFSet.{0}) : Prop where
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
  choice : ∀ a ∈ M, (∀ x ∈ a, ∃ y, y ∈ x) →
    ∃ c ∈ M, ∀ x ∈ a, ∃ y ∈ x, ∀ z, ZFSet.pair x z ∈ c ↔ z = y

/-- The restriction of the function F to the ordinal n, as a set of ordered pairs, is a member of M. -/
def FnIn (M : Set ZFSet.{0}) (n : Ordinal.{0}) (F : Ordinal.{0} → Ordinal.{0}) : Prop :=
  ∃ w ∈ M, ∀ z, z ∈ w ↔ ∃ x < n, z = ZFSet.pair x.toZFSet (F x).toZFSet

/-- l is an infinite regular cardinal in the sense of M: functions in M from smaller ordinals to l are bounded. -/
def RegularIn (M : Set ZFSet.{0}) (l : Ordinal.{0}) : Prop :=
  Ordinal.omega0 ≤ l ∧ l.toZFSet ∈ M ∧
    ∀ n < l, ∀ F, FnIn M n F → (∀ x < n, F x < l) → ∃ b < l, ∀ x < n, F x < b

/-- M contains an injection of n into l. -/
def InjIn (M : Set ZFSet.{0}) (n l : Ordinal.{0}) : Prop :=
  ∃ F, FnIn M n F ∧ Set.InjOn F (Set.Iio n) ∧ ∀ x < n, F x < l

/-- t is the successor cardinal of l in the sense of M: the least ordinal without an injection into l in M. -/
def SuccIn (M : Set ZFSet.{0}) (l t : Ordinal.{0}) : Prop :=
  t.toZFSet ∈ M ∧ ¬ InjIn M t l ∧ ∀ n < t, InjIn M n l

theorem main :
    (∀ M : Set ZFSet.{0}, InnerZFC M → ∀ l t : Ordinal.{0}, RegularIn M l → SuccIn M l t →
      ℵ₀ < l.cof → l.cof < l.card.ord.cof → t.card = l.card) ∧
    (∀ M : Set ZFSet.{0}, InnerZFC M → ∀ l t : Ordinal.{0},
      SuccIn M (Ordinal.omega 2) l → RegularIn M l → SuccIn M l t →
      l.cof = ℵ₁ → t.card = Cardinal.aleph 2) := by
  sorry

end OMA.S_mo_465954
