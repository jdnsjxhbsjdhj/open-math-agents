import Mathlib

/-!
# Weak extender models without choice: stationary partitions and well-ordering P_kappa(lambda)

Source: https://mathoverflow.net/questions/469516
Credit: @Kay0k1

The post asks for a weak extender model N of ZF for the supercompactness of kappa such that for large lambda no set
generic extension of N well-orders P_kappa(lambda) of N.  This file proves an obstruction: N can then contain
no partition of points of cofinality omega below lambda into lambda many stationary sets, although V has one.

Let kappa < lambda be regular uncountable, U a normal fine kappa-complete ultrafilter on P_kappa(lambda), and Nn the
family of subsets of lambda lying in N, with Nn in U.  main proves:
1. covering: each small set, that is a set of size less than kappa, is contained in a small member of Nn, and if a point x
   has a small cofinal subset then some small member of Nn is cofinal in x.  So a cardinal which is regular in N
   and at least kappa has cofinality at least kappa in V.  No choice in N is used;
2. let S be a lambda-sequence of disjoint stationary sets of points of cofinality omega, and assume Nn is closed
   under topological closure.  Let X be the set of small t in Nn without a last element which consist exactly of
   the a such that S a is stationary in sup t with respect to clubs from Nn.  Then X is in U, and a member of X
   is determined by its supremum;
3. every small t has a unique first cover x in X, and t is determined by x together with a subset of kappa,
   the set of positions of the elements of t in x.
X and the two maps are defined from S and Nn alone.  So if S is in N, then N well-orders P_kappa(lambda) of N as soon
as the power set of kappa in N is well-ordered, which happens in a set generic extension of N.

Conventions.  The type L l is the set of ordinals below l.  N enters only through the family Nn.
Scope: the existence of a model N as in the post is not decided, and N is not required to have choice.
-/

namespace OMA.S_mo_469516

open Cardinal

universe u

/-- The well-ordered set of ordinals below the cardinal l. -/
abbrev L (l : Cardinal.{u}) : Type u := l.ord.ToType

/-- U is a normal fine k-complete ultrafilter on the sets of size less than k. -/
structure NormalFine {A : Type u} (k : Cardinal.{u}) (U : Ultrafilter (Set A)) : Prop where
  small : ∀ᶠ t : Set A in (U : Filter (Set A)), #t < k
  fine : ∀ a, ∀ᶠ t : Set A in (U : Filter (Set A)), a ∈ t
  complete : ∀ (I : Type u) (p : I → Set A → Prop), #I < k →
    (∀ i, ∀ᶠ t : Set A in (U : Filter (Set A)), p i t) → ∀ᶠ t : Set A in (U : Filter (Set A)), ∀ i, p i t
  normal : ∀ f : Set A → A, (∀ᶠ t : Set A in (U : Filter (Set A)), f t ∈ t) →
    ∃ a, ∀ᶠ t : Set A in (U : Filter (Set A)), f t = a

section
variable {A : Type u} [LinearOrder A]

/-- x is a limit of members of C below x. -/
def Lim (C : Set A) (x : A) : Prop := (∃ a, a < x) ∧ ∀ a < x, ∃ b ∈ C, a < b ∧ b < x

/-- C is closed and unbounded in the initial segment B. -/
def Club (B C : Set A) : Prop :=
  C ⊆ B ∧ (∀ a ∈ B, ∃ b ∈ C, a < b) ∧ ∀ d ∈ B, Lim C d → d ∈ C

/-- S meets every closed unbounded subset of B which belongs to the family Nn. -/
def Stat (Nn : Set (Set A)) (B S : Set A) : Prop := ∀ C ∈ Nn, Club B C → ∃ x ∈ S, x ∈ C

/-- x has cofinality omega. -/
def CofOmega (x : A) : Prop := ∃ e : ℕ → A, (∀ n, e n < x) ∧ ∀ a < x, ∃ n, a ≤ e n

/-- The closure of t in its supremum. -/
def closureIn (t : Set A) : Set A := {x | (∃ b ∈ t, x ≤ b) ∧ (x ∈ t ∨ Lim t x)}

/-- The sets t in Nn of size less than k, without last element, which consist of all a such that S a is
stationary in sup t with respect to Nn. -/
def Solovay (k : Cardinal.{u}) (Nn : Set (Set A)) (S : A → Set A) : Set (Set A) :=
  {t | t ∈ Nn ∧ #t < k ∧ (∀ a ∈ t, ∃ b ∈ t, a < b) ∧
    ∃ d, IsLUB t d ∧ t = {a | Stat Nn (Set.Iio d) (S a)}}

/-- x is the member of X with least supremum which covers t. -/
def FirstCover (X : Set (Set A)) (t x : Set A) : Prop :=
  x ∈ X ∧ t ⊆ x ∧ ∀ y ∈ X, t ⊆ y → ∀ d e, IsLUB x d → IsLUB y e → d ≤ e

/-- The positions of the elements of t in x: the order types of the initial segments of x they cut. -/
noncomputable def pos [WellFoundedLT A] (x t : Set A) : Set Ordinal.{u} :=
  {o | ∃ a ∈ t, Ordinal.type (fun b c : {b // b ∈ x ∧ b < a} => b < c) = o}

end

theorem main : ∀ (k l : Cardinal.{u}), k.IsRegular → l.IsRegular → ℵ₀ < k → k < l →
    ∀ (U : Ultrafilter (Set (L l))) (Nn : Set (Set (L l))), NormalFine k U →
    (∀ᶠ t in (U : Filter (Set (L l))), t ∈ Nn) →
    -- 1. covering
    (∀ s : Set (L l), #s < k → ∃ t ∈ Nn, #t < k ∧ s ⊆ t) ∧
    (∀ (x : L l) (s : Set (L l)), #s < k → Lim s x → ∃ t ∈ Nn, #t < k ∧ Lim t x) ∧
    -- 2, 3. a sequence of disjoint stationary sets gives a coding of the small sets
    ∀ S : L l → Set (L l), (∀ t ∈ Nn, closureIn t ∈ Nn) → (∀ a, ∀ x ∈ S a, CofOmega x) →
      (∀ a b x, x ∈ S a → x ∈ S b → a = b) → (∀ a, Stat Set.univ Set.univ (S a)) →
      (∀ᶠ t in (U : Filter (Set (L l))), t ∈ Solovay k Nn S) ∧
      (∀ t ∈ Solovay k Nn S, ∀ s ∈ Solovay k Nn S, ∀ d, IsLUB t d → IsLUB s d → t = s) ∧
      (∀ t : Set (L l), #t < k → ∃! x, FirstCover (Solovay k Nn S) t x) ∧
      ∀ t s x : Set (L l), FirstCover (Solovay k Nn S) t x → FirstCover (Solovay k Nn S) s x →
        (∀ o ∈ pos x t, o < k.ord) ∧ (pos x t = pos x s → t = s) := by
  sorry

end OMA.S_mo_469516
