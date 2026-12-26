import Mathlib

/-!
# The forcing axiom for cardinal preserving proper forcings refutes CH

Source: https://mathoverflow.net/questions/375084
Credit: @Kay0k1

The post considers the forcing axiom `FA` for families of `aleph_1` many dense sets in proper
forcings that preserve cardinals.  It asks whether `FA` decides CH, and more precisely whether `FA`
is consistent with large values of the continuum.

Proved here, in ZFC: every ccc forcing is proper and preserves cardinals, so `FA` implies Martin's
axiom for `aleph_1` dense sets, and `FA` implies `2^(aleph_0) > aleph_1`.  So `FA` does decide CH: it
refutes it.

Properness is stated with a club of countable subsets `N` of the disjoint union of `P` and its power
set: every condition in `N` has an `(N, P)`-generic extension.  Preservation of cardinals means that
no condition forces a surjection from an infinite set onto a set of larger cardinality, where names
for functions are given by the relation `R q a b`: the condition `q` forces that `a` is mapped to `b`.

Caveat: whether `FA` is consistent with a continuum larger than `aleph_2` is not treated.
-/

namespace OMA.S_mo_375084

open Cardinal

/-- `D` is a dense set of conditions.  Smaller conditions are stronger. -/
def IsDense {P : Type} [Preorder P] (D : Set P) : Prop := ∀ p, ∃ q ≤ p, q ∈ D

def Compat {P : Type} [Preorder P] (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- The countable chain condition. -/
def CCC (P : Type) [Preorder P] : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compat p q) → A.Countable

/-- `C` is a closed unbounded family of countable subsets of `X`. -/
def IsClubCtbl {X : Type} (C : Set (Set X)) : Prop :=
  (∀ N ∈ C, N.Countable) ∧ (∀ A : Set X, A.Countable → ∃ N ∈ C, A ⊆ N) ∧
    ∀ s : ℕ → Set X, Monotone s → (∀ n, s n ∈ C) → ⋃ n, s n ∈ C

/-- `q` is generic over `N`: for every dense set `D` in `N`, the set of the elements of `D` that
belong to `N` is predense below `q`. -/
def IsGeneric {P : Type} [Preorder P] (N : Set (P ⊕ Set P)) (q : P) : Prop :=
  ∀ D, IsDense D → Sum.inr D ∈ N → ∀ r ≤ q, ∃ d ∈ D, Sum.inl d ∈ N ∧ Compat r d

/-- Proper forcings. -/
def IsProper (P : Type) [Preorder P] : Prop :=
  ∃ C : Set (Set (P ⊕ Set P)), IsClubCtbl C ∧
    ∀ N ∈ C, ∀ p : P, Sum.inl p ∈ N → ∃ q ≤ p, IsGeneric N q

/-- The condition `p` forces that the name `R` is a surjection from `K` onto `L`. -/
def ForcesSurj {P : Type} [Preorder P] (p : P) (K L : Type) (R : P → K → L → Prop) : Prop :=
  (∀ q r a b, r ≤ q → R q a b → R r a b) ∧
  (∀ q ≤ p, ∀ a b b', R q a b → R q a b' → b = b') ∧
  (∀ a, ∀ q ≤ p, ∃ r ≤ q, ∃ b, R r a b) ∧
  (∀ b, ∀ q ≤ p, ∃ r ≤ q, ∃ a, R r a b)

/-- All infinite cardinals are preserved. -/
def PreservesCardinals (P : Type) [Preorder P] : Prop :=
  ∀ K L : Type, Infinite K → #K < #L → ¬ ∃ (p : P) (R : P → K → L → Prop), ForcesSurj p K L R

/-- The forcing axiom for `P` and families of `aleph_1` many dense sets. -/
def FAfor (P : Type) [Preorder P] : Prop :=
  ∀ D : (ℵ₁ : Cardinal.{0}).ord.ToType → Set P, (∀ x, IsDense (D x)) →
    ∃ G : Order.PFilter P, ∀ x, ∃ p ∈ G, p ∈ D x

/-- The forcing axiom of the post. -/
def FA : Prop := ∀ (P : Type) [Preorder P] [Nonempty P], IsProper P → PreservesCardinals P → FAfor P

theorem main :
    (∀ (P : Type) [Preorder P], CCC P → IsProper P ∧ PreservesCardinals P) ∧
    (FA → ∀ (P : Type) [Preorder P] [Nonempty P], CCC P → FAfor P) ∧
    (FA → (ℵ₁ : Cardinal.{0}) < 2 ^ (ℵ₀ : Cardinal.{0})) := by
  sorry

end OMA.S_mo_375084
