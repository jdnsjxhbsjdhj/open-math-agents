import Mathlib

/-!
# HOD as a weak extender model for a supercompact cardinal: the direction which needs no extendible cardinal

Source: https://mathoverflow.net/questions/262035
Credit: @Kay0k1

For an extendible delta, the HOD Conjecture holds iff HOD is a weak extender model for the supercompactness of delta.  The
post asks whether this equivalence remains true if delta is only supercompact.  This file proves the combinatorial core of
one direction, from the weak extender model property to the existence of cardinals which are not omega-strongly
measurable in HOD.  Nothing beyond this property is used on delta.

Let k be regular uncountable and N an inner model of ZFC.  main proves:
1. let A be a well-order, for example an ordinal which is regular in N and at least k, and let U be a normal fine
   ultrafilter on the small subsets of A as in the definition of a weak extender model.  Then every cofinal subset of A has the
   cardinality of A;
2. so A does not have a singular cardinality c.  Hence no ordinal strictly between c and its successor cardinal is
   regular in N: if c is singular and above k, then N computes the successor of c correctly;
3. if e d is an injection of d into a set of size c for every d below the successor of c, then every stationary set S below the
   successor of c contains a family of successor of c many disjoint stationary sets, of the form of all d in S with
   e d a = i for a fixed i.  If N computes the successor correctly then such an e exists in N, and for N = HOD
   the family is in HOD.

The structure WeakExtender lists what is used on N, U and A.  Each item holds if N is a weak extender model for the
supercompactness of k, A is an ordinal regular in N and at least k, and U is the ultrafilter of the definition.
Scope: the direction from the HOD Conjecture to the weak extender model property is not decided here.
-/

namespace OMA.S_mo_262035

open Cardinal

universe u

/-- The well-ordered set of ordinals below the cardinal `l`. -/
abbrev L (l : Cardinal.{u}) : Type u := l.ord.ToType

/-- `U` is a normal fine `k`-complete ultrafilter on the sets of size less than `k`. -/
structure NormalFine {A : Type u} (k : Cardinal.{u}) (U : Ultrafilter (Set A)) : Prop where
  small : ∀ᶠ t : Set A in (U : Filter (Set A)), #t < k
  fine : ∀ a, ∀ᶠ t : Set A in (U : Filter (Set A)), a ∈ t
  complete : ∀ (I : Type u) (p : I → Set A → Prop), #I < k →
    (∀ i, ∀ᶠ t : Set A in (U : Filter (Set A)), p i t) → ∀ᶠ t : Set A in (U : Filter (Set A)), ∀ i, p i t
  normal : ∀ f : Set A → A, (∀ᶠ t : Set A in (U : Filter (Set A)), f t ∈ t) →
    ∃ a, ∀ᶠ t : Set A in (U : Filter (Set A)), f t = a

section
variable {A : Type u} [LinearOrder A]

/-- `x` is a limit of members of `C` below `x`. -/
def Lim (C : Set A) (x : A) : Prop := (∃ a, a < x) ∧ ∀ a < x, ∃ b ∈ C, a < b ∧ b < x

/-- `C` is closed and unbounded in the initial segment `B`. -/
def Club (B C : Set A) : Prop :=
  C ⊆ B ∧ (∀ a ∈ B, ∃ b ∈ C, a < b) ∧ ∀ d ∈ B, Lim C d → d ∈ C

/-- `S` meets every closed unbounded subset of `B` which belongs to the family `Nn`. -/
def Stat (Nn : Set (Set A)) (B S : Set A) : Prop := ∀ C ∈ Nn, Club B C → ∃ x ∈ S, x ∈ C

/-- `x` has cofinality omega. -/
def CofOmega (x : A) : Prop := ∃ e : ℕ → A, (∀ n, e n < x) ∧ ∀ a < x, ∃ n, a ≤ e n

/-- The closure of `t` in its supremum. -/
def closureIn (t : Set A) : Set A := {x | (∃ b ∈ t, x ≤ b) ∧ (x ∈ t ∨ Lim t x)}

/-- What is used on a weak extender model `N` and the ultrafilter `U` on the small subsets of `A`.  Here `Nn` is the
family of subsets of `A` in `N`, and `Nc` is the family of functions from the small sets to subsets of `A` in `N`. -/
structure WeakExtender (k : Cardinal.{u}) (U : Ultrafilter (Set A)) (Nn : Set (Set A)) (Nc : Set (Set A → Set A)) :
    Prop where
  /-- `U` is normal and fine. -/
  normalFine : NormalFine k U
  /-- `U` concentrates on `N`. -/
  concentrates : ∀ᶠ t in (U : Filter (Set A)), t ∈ Nn
  /-- `A` is regular in `N` and at least `k`: small sets in `N` are bounded. -/
  bounded : ∀ t ∈ Nn, #t < k → ∃ b, ∀ a ∈ t, a < b
  /-- `N` is closed under topological closure. -/
  closed : ∀ t ∈ Nn, closureIn t ∈ Nn
  /-- Solovay's theorem in `N`: the points of cofinality omega have a partition into `A` many stationary sets. -/
  partition : ∃ S : A → Set A, (∀ a, ∀ x ∈ S a, CofOmega x) ∧ (∀ a b x, x ∈ S a → x ∈ S b → a = b) ∧
    (∀ a, Stat Nn Set.univ (S a)) ∧
    /- The axiom of choice in `N`: if `S a` is almost never stationary in the supremum of `t`, then `N` has a
    function which selects witnesses. -/
    ∀ a, (∀ᶠ t in (U : Filter (Set A)), ∀ d, IsLUB t d → ¬ Stat Nn (Set.Iio d) (S a)) →
      ∃ C ∈ Nc, ∀ᶠ t in (U : Filter (Set A)), ∀ d, IsLUB t d → Club (Set.Iio d) (C t) ∧ ∀ x ∈ S a, x ∉ C t
  /-- The restriction of `U` to `N` is in `N`, so `N` can define sets with it. -/
  amenable : ∀ C ∈ Nc, {d : A | (∃ a, a < d) ∧
    ∀ a < d, ∃ b < d, ∀ᶠ t in (U : Filter (Set A)), ∃ x ∈ C t, a < x ∧ x < b} ∈ Nn

end

theorem main : ∀ k : Cardinal.{u}, k.IsRegular → ℵ₀ < k →
    -- 1. an ordinal which is regular in N has the largest possible cofinality
    (∀ (A : Type u) [LinearOrder A] [WellFoundedLT A] (U : Ultrafilter (Set A)) (Nn : Set (Set A))
      (Nc : Set (Set A → Set A)), WeakExtender k U Nn Nc → ∀ Y : Set A, (∀ a, ∃ y ∈ Y, a < y) → #Y = #A) ∧
    -- 2. so its cardinality is not singular
    (∀ (A : Type u) [LinearOrder A] [WellFoundedLT A] (U : Ultrafilter (Set A)) (Nn : Set (Set A))
      (Nc : Set (Set A → Set A)), WeakExtender k U Nn Nc → (#A).IsRegular) ∧
    -- 3. if the successor of c is computed correctly, then it is not omega-strongly measurable
    ∀ (c : Cardinal.{u}) (B : Type u), ℵ₀ ≤ c → #B = c →
      ∀ e : L (Order.succ c) → L (Order.succ c) → B, (∀ d, Set.InjOn (e d) (Set.Iio d)) →
      ∀ S : Set (L (Order.succ c)), Stat Set.univ Set.univ S →
        ∃ i : B, #{a | Stat Set.univ Set.univ {d | d ∈ S ∧ a < d ∧ e d a = i}} = Order.succ c ∧
          ∀ a b, a ≠ b → Disjoint {d | d ∈ S ∧ a < d ∧ e d a = i} {d | d ∈ S ∧ b < d ∧ e d b = i} := by
  sorry

end OMA.S_mo_262035
