import Mathlib

/-!
# Collapsing kappa^++ by a full support product of Levy collapses

Source: https://mathoverflow.net/questions/466283
Credit: @Kay0k1

Let K be a singular strong limit cardinal of cofinality omega with 2^K = K^++, the supremum of an
increasing sequence of regular cardinals k 0 < k 1 < ....  The post asks whether the full support product
P of the Levy collapses Col((k n)^++, < k (n+1)) necessarily collapses K^++, and notes that it does if the
product of the (k n)^++ modulo finite has a scale of length K^+.

The theorem proves a dichotomy which covers every other case but one: P collapses K^++ to K^+ unless
the product of the (k n)^++ modulo finite has a scale of length exactly K^++.  In fact an unbounded family
of size K^+ is enough for the collapse, a cofinal one is not needed.  So the naive approach can work only
when the true cofinality of the product of the (k n)^++ is K^++.

Conventions.  T c is the set of ordinals below the cardinal c, as a well-ordered type.  Coll l m is
Col(l, < m): partial functions p on m x l with fewer than l values and p(b, x) < b.  A forcing P adds a
surjection from a set of size at most a onto a set of size b when there is a name R for it: R p i j reads
that p forces the value at i to be j; this is persistent, single valued, and every j is taken densely.
Smaller conditions are stronger.
Scope: whether P preserves K^++ in the remaining case is not decided.
-/

namespace OMA.S_mo_466283

open Cardinal Order

universe u

/-- The well-ordered set of ordinals below c. -/
abbrev T (c : Cardinal.{u}) : Type u := c.ord.ToType

/-- Conditions of the Levy collapse Col(l, < m). -/
structure Coll (l m : Cardinal.{u}) where
  fn : T m → T l → Option (T m)
  below : ∀ b x y, fn b x = some y → y < b
  small : #{z : T m × T l // fn z.1 z.2 ≠ none} < l

instance (l m : Cardinal.{u}) : Preorder (Coll l m) where
  le q p := ∀ b x y, p.fn b x = some y → q.fn b x = some y
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h1 h2 b x y h := h1 b x y (h2 b x y h)

/-- The full support product of Col((k n)^++, < k (n+1)). -/
abbrev Prd (k : ℕ → Cardinal.{u}) : Type u := ∀ n, Coll (succ (succ (k n))) (k (n + 1))

/-- The forcing P adds a surjection from a set of size at most a onto a set of size b. -/
def Collapses (P : Type u) [Preorder P] (a b : Cardinal.{u}) : Prop :=
  ∃ (I J : Type u), #I ≤ a ∧ #J = b ∧ ∃ R : P → I → J → Prop,
    (∀ p q i j, q ≤ p → R p i j → R q i j) ∧
    (∀ p i j j', R p i j → R p i j' → j = j') ∧
    ∀ j p, ∃ q ≤ p, ∃ i, R q i j

/-- The product of the cardinals (k n)^++. -/
abbrev Fns (k : ℕ → Cardinal.{u}) : Type u := ∀ n, T (succ (succ (k n)))

/-- A scale of length t: increasing and cofinal modulo finite in the product of the (k n)^++. -/
def HasScale (k : ℕ → Cardinal.{u}) (t : Cardinal.{u}) : Prop :=
  ∃ f : T t → Fns k, (∀ a b, a < b → ∀ᶠ n in Filter.atTop, f a n < f b n) ∧
    ∀ g : Fns k, ∃ a, ∀ᶠ n in Filter.atTop, g n < f a n

/-- A family of at most c functions which is unbounded modulo finite. -/
def HasUnbounded (k : ℕ → Cardinal.{u}) (c : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (f : I → Fns k), #I ≤ c ∧ ∀ g : Fns k, ∃ i, ¬ ∀ᶠ n in Filter.atTop, f i n < g n

theorem main : ∀ (k : ℕ → Cardinal.{u}) (K : Cardinal.{u}), StrictMono k → (∀ n, (k n).IsRegular) →
    K = ⨆ n, k n → K.IsStrongLimit → 2 ^ K = succ (succ K) →
    (HasUnbounded k (succ K) → Collapses (Prd k) (succ K) (succ (succ K))) ∧
    (HasScale k (succ K) → Collapses (Prd k) (succ K) (succ (succ K))) ∧
    (Collapses (Prd k) (succ K) (succ (succ K)) ∨ HasScale k (succ (succ K))) := by
  sorry

end OMA.S_mo_466283
