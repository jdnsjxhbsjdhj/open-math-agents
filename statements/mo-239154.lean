import Mathlib

/-!
# Strongly compact cardinals with unboundedly many measurable cardinals below

Source: https://mathoverflow.net/questions/239154
Credit: @Kay0k1

The post asks: if kappa is strongly compact, is there an inner model M in which kappa is strongly compact
and the measurable cardinals below kappa are unbounded in kappa?

The theorem gives two cases in which the universe itself is such a model, that is, M = V works.
1. kappa is supercompact.  Then kappa is strongly compact and measurable, and the measurable cardinals below
   kappa are unbounded in kappa.
2. kappa is measurable and a limit of strongly compact cardinals (Menas).  Then kappa is strongly compact and
   the measurable cardinals below kappa are unbounded in kappa.
Both are theorems of ZFC, so they hold in every inner model of ZFC.  Hence the answer to the question is yes as soon as
some inner model satisfies the hypothesis of 1 or of 2.  For an arbitrary strongly compact kappa the question
is not decided here.

Conventions.  Supercompactness is stated with normal fine ultrafilters on the sets of size less than kappa, strong
compactness with the extension of kappa-complete filters to kappa-complete ultrafilters.  The filter class
CardinalInterFilter F k says that F is closed under intersections of fewer than k members.
-/

namespace OMA.S_mo_239154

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

/-- `k` is strongly compact: every `k`-complete filter extends to a `k`-complete ultrafilter. -/
def StronglyCompact (k : Cardinal.{u}) : Prop :=
  ℵ₀ < k ∧ k.IsRegular ∧ ∀ (S : Type u) (F : Filter S), F.NeBot → CardinalInterFilter F k →
    ∃ U : Ultrafilter S, (U : Filter S) ≤ F ∧ CardinalInterFilter (U : Filter S) k

/-- `k` is measurable: a set of size `k` carries a nonprincipal `k`-complete ultrafilter. -/
def Measurable (k : Cardinal.{u}) : Prop :=
  ℵ₀ < k ∧ ∃ (X : Type u) (U : Ultrafilter X), #X = k ∧ CardinalInterFilter (U : Filter X) k ∧ ∀ x, {x} ∉ U

/-- The cardinals with property `Q` are unbounded below `k`. -/
def UnboundedBelow (Q : Cardinal.{u} → Prop) (k : Cardinal.{u}) : Prop :=
  ∀ a < k, ∃ m, a < m ∧ m < k ∧ Q m

theorem main : ∀ k : Cardinal.{u},
    (Supercompact k → StronglyCompact k ∧ Measurable k ∧ UnboundedBelow Measurable k) ∧
    (Measurable k → UnboundedBelow StronglyCompact k →
      StronglyCompact k ∧ UnboundedBelow Measurable k) := by
  sorry

end OMA.S_mo_239154
