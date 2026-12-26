import Mathlib

/-!
# Collapsing the successor of the singular cardinal kappa^(+omega) above a supercompact cardinal

Source: https://mathoverflow.net/questions/370678
Credit: @Kay0k1

The post asks for a forcing that collapses kappa^(+omega+1) to kappa^(+omega), preserves all kappa^(+n) and keeps
kappa supercompact.  The theorem is an obstruction, proved in ZFC from kappa supercompact in the ground model:
1. (kappa^(+omega))^omega = kappa^(+omega+1), a case of a theorem of Solovay;
2. every forcing that collapses kappa^(+omega+1) to kappa^(+omega) and preserves all kappa^(+n) adds a new
   omega-sequence of elements of kappa^(+omega), below some condition;
3. so no countably closed forcing does it.  In particular no kappa-directed closed forcing does it, and
   the indestructibility of supercompactness under such forcings cannot be used to answer the post.
Whether a forcing that adds such a sequence can keep kappa supercompact is not decided here.

Conventions.  A forcing is a type P with a preorder, and smaller conditions are stronger.  A name for a function from X
to Y is given by the relation R p x y: the condition p forces the value at x to be y.  Cardinals are represented by the
well-ordered types of their initial ordinals.
-/

namespace OMA.S_mo_370678

open Cardinal

universe u

/-- `U` is a normal fine `k`-complete ultrafilter on the subsets of `A` of size less than `k`. -/
structure NormalFine {A : Type u} (k : Cardinal.{u}) (U : Ultrafilter (Set A)) : Prop where
  small : ∀ᶠ t : Set A in (U : Filter (Set A)), #t < k
  fine : ∀ a, ∀ᶠ t : Set A in (U : Filter (Set A)), a ∈ t
  complete : ∀ (I : Type u) (p : I → Set A → Prop), #I < k →
    (∀ i, ∀ᶠ t : Set A in (U : Filter (Set A)), p i t) → ∀ᶠ t : Set A in (U : Filter (Set A)), ∀ i, p i t
  normal : ∀ f : Set A → A, (∀ᶠ t : Set A in (U : Filter (Set A)), f t ∈ t) →
    ∃ a, ∀ᶠ t : Set A in (U : Filter (Set A)), f t = a

/-- `k` is supercompact. -/
def Supercompact (k : Cardinal.{u}) : Prop :=
  ℵ₀ < k ∧ ∀ A : Type u, k ≤ #A → ∃ U : Ultrafilter (Set A), NormalFine k U

/-- The cardinal `k^(+n)`. -/
noncomputable def plus (k : Cardinal.{u}) (n : ℕ) : Cardinal.{u} := Order.succ^[n] k

/-- The cardinal `k^(+ω)`, the supremum of all `k^(+n)`. -/
noncomputable def plusOmega (k : Cardinal.{u}) : Cardinal.{u} := ⨆ n, plus k n

/-- The well-ordered set of ordinals below the cardinal `l`. -/
abbrev L (l : Cardinal.{u}) : Type u := l.ord.ToType

/-- `R` is a name for a function from `X` to `Y` below the condition `p`. -/
structure IsName {P : Type u} [Preorder P] {X Y : Type u} (p : P) (R : P → X → Y → Prop) : Prop where
  mono : ∀ q r x y, r ≤ q → R q x y → R r x y
  unique : ∀ q x y z, R q x y → R q x z → y = z
  total : ∀ q ≤ p, ∀ x, ∃ r ≤ q, ∃ y, R r x y

/-- Some condition of `P` forces a function from `m` onto `l`. -/
def Collapses (P : Type u) [Preorder P] (l m : Cardinal.{u}) : Prop :=
  ∃ (p : P) (R : P → L m → L l → Prop), IsName p R ∧ ∀ q ≤ p, ∀ y, ∃ r ≤ q, ∃ x, R r x y

/-- Some condition of `P` forces that a function from `ω` to `l` is not in the ground model: no stronger
condition forces it to be equal to a given function `g`. -/
def AddsOmegaSequence (P : Type u) [Preorder P] (l : Cardinal.{u}) : Prop :=
  ∃ (p : P) (R : P → ULift.{u} ℕ → L l → Prop), IsName p R ∧
    ¬ ∃ q ≤ p, ∃ g : ULift.{u} ℕ → L l, ∀ n, ∀ r ≤ q, ∃ s ≤ r, R s n (g n)

/-- Every descending sequence of conditions has a lower bound. -/
def CountablyClosed (P : Type u) [Preorder P] : Prop :=
  ∀ f : ℕ → P, (∀ n, f (n + 1) ≤ f n) → ∃ q, ∀ n, q ≤ f n

theorem main : ∀ k : Cardinal.{u}, Supercompact k →
    plusOmega k ^ ℵ₀ = Order.succ (plusOmega k) ∧
    ∀ (P : Type u) [Preorder P], (∀ n, ¬ Collapses P (plus k (n + 1)) (plus k n)) →
      Collapses P (Order.succ (plusOmega k)) (plusOmega k) →
        AddsOmegaSequence P (plusOmega k) ∧ ¬ CountablyClosed P := by
  sorry

end OMA.S_mo_370678
