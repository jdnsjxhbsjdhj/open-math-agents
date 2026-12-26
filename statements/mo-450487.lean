import Mathlib

/-!
# Saturated ideals do not give the precipitousness of the nonstationary ideal on the successor of a singular cardinal

Source: https://mathoverflow.net/questions/450487
Credit: @Kay0k1

The post asks for the exact consistency strength of the statement that the nonstationary ideal NS on the successor of a singular
cardinal k is precipitous.  As an upper bound it proposes to use saturated ideals on every regular cardinal, which are
consistent relative to a huge cardinal by a theorem of Foreman.

main proves two facts about this route.
1. A saturated ideal is precipitous: if lam is an uncountable cardinal and J is a lam-complete ideal such that each family
   of J-positive sets with pairwise intersections in J has at most lam members, then J is precipitous.
2. The ideal NS on the successor of a singular cardinal k is never saturated: there are k^(++) stationary subsets of k^+ with
   pairwise nonstationary intersections.

So a saturated ideal on k^+ is precipitous, but it cannot be the nonstationary ideal.  The upper bound suggested in the
post therefore does not apply to NS as it stands, and the precipitousness of NS on k^+ has to be obtained without saturation.

Conventions.  An ideal is given by its members J, sets of ordinals; positive means not in J.  Precipitous is the standard
combinatorial characterization of Jech and Prikry: for every positive S and all maximal antichains W 0, W 1, ... of
positive subsets of S, each refining the previous one, there is a decreasing choice X n in W n with nonempty intersection.
Closed unbounded sets and stationary sets are taken in the ordinal L.
Scope: the exact consistency strength is not determined, and nothing is said about lower bounds.  Part 2 is a theorem of
Shelah, part 1 is classical.
-/

namespace OMA.S_mo_450487

open Cardinal

/-- C is a closed unbounded subset of the ordinal L. -/
def ClubIn (L : Ordinal.{0}) (C : Set Ordinal.{0}) : Prop :=
  C ⊆ Set.Iio L ∧ (∀ x < L, ∃ y ∈ C, x < y) ∧
    ∀ x < L, x ≠ 0 → (∀ y < x, ∃ z ∈ C, y < z ∧ z < x) → x ∈ C

/-- S is stationary in L. -/
def StatIn (L : Ordinal.{0}) (S : Set Ordinal.{0}) : Prop :=
  ∀ C, ClubIn L C → ∃ x ∈ C, x ∈ S

/-- J is an ideal, closed under unions of fewer than lam sets. -/
structure CompleteIdeal (lam : Cardinal.{0}) (J : Set (Set Ordinal.{0})) : Prop where
  subset : ∀ X ∈ J, ∀ Y ⊆ X, Y ∈ J
  union : ∀ F ⊆ J, #F < Cardinal.lift.{1} lam → ⋃₀ F ∈ J

/-- Each family of positive sets with pairwise intersections in J has at most lam members. -/
def Saturated (lam : Cardinal.{0}) (J : Set (Set Ordinal.{0})) : Prop :=
  ∀ F : Set (Set Ordinal.{0}), (∀ X ∈ F, X ∉ J) → (∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → X ∩ Y ∈ J) →
    #F ≤ Cardinal.lift.{1} lam

/-- W is a maximal family of positive subsets of S with pairwise intersections in J. -/
structure MaxAntichain (J : Set (Set Ordinal.{0})) (S : Set Ordinal.{0}) (W : Set (Set Ordinal.{0})) : Prop where
  sub : ∀ X ∈ W, X ⊆ S ∧ X ∉ J
  anti : ∀ X ∈ W, ∀ Y ∈ W, X ≠ Y → X ∩ Y ∈ J
  max : ∀ X ⊆ S, X ∉ J → ∃ Y ∈ W, X ∩ Y ∉ J

/-- J is precipitous. -/
def Precipitous (J : Set (Set Ordinal.{0})) : Prop :=
  ∀ S, S ∉ J → ∀ W : ℕ → Set (Set Ordinal.{0}), (∀ n, MaxAntichain J S (W n)) →
    (∀ n, ∀ X ∈ W (n + 1), ∃ Y ∈ W n, X ⊆ Y) →
    ∃ X : ℕ → Set Ordinal.{0}, (∀ n, X n ∈ W n) ∧ (∀ n, X (n + 1) ⊆ X n) ∧ (⋂ n, X n).Nonempty

theorem main :
    (∀ (lam : Cardinal.{0}) (J : Set (Set Ordinal.{0})), ℵ₀ < lam → CompleteIdeal lam J → Saturated lam J →
      Precipitous J) ∧
    (∀ k : Cardinal.{0}, ℵ₀ ≤ k → k.ord.cof < k →
      ∃ A : Ordinal.{0} → Set Ordinal.{0},
        (∀ x < (Order.succ (Order.succ k)).ord, A x ⊆ Set.Iio (Order.succ k).ord ∧ StatIn (Order.succ k).ord (A x)) ∧
        ∀ x < (Order.succ (Order.succ k)).ord, ∀ y < (Order.succ (Order.succ k)).ord, x ≠ y →
          ¬ StatIn (Order.succ k).ord (A x ∩ A y)) := by
  sorry

end OMA.S_mo_450487
