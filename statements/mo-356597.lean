import Mathlib

/-!
# Generic points of set algebras: the theorems of Vopenka, Bukovsky and the extender algebra

Source: https://mathoverflow.net/questions/356597
Credit: @Kay0k1

The post is about inner models M such that every set of V is set generic over M, for example HOD (Vopenka)
and iterates of mice with Woodin cardinals (the extender algebra). The theorem isolates the combinatorics common to
these cases, for algebras of sets in place of algebras coded in M.

Let B be a field of subsets of X closed under unions of fewer than lam members, and let kappa < lam be regular.
Part 1 (extender algebra and Vopenka algebra): let I be an ideal of B such that B modulo I is kappa-c.c. A point x
of X lies in no member of I if and only if the family of members of B containing x is a generic filter for B modulo I,
meeting all dense sets.
Part 2 (Bukovsky): for a set Y of points, uniform covering is equivalent to simultaneous genericity. There is a function
F choosing from each family W of fewer than lam members of B a subfamily F W of size below kappa which still covers
the points of Y covered by W, if and only if there is a lam-complete ideal I of B with kappa-c.c. quotient such that all points of
Y are generic for B modulo I.

Reading: X is the power set of an ordinal, the members of B are given by infinitary propositional formulas, and I
is the ideal of formulas refuted by a theory.
Conventions. The order on positive sets is inclusion modulo I.
Scope: inner models are not formalized, and the intersection asked for in the post is not computed.
-/

namespace OMA.S_mo_356597

open Cardinal

universe u

variable {X : Type u}

/-- A field of sets closed under unions of fewer than l members. -/
structure IsField (l : Cardinal.{u}) (B : Set (Set X)) : Prop where
  compl : ∀ A ∈ B, Aᶜ ∈ B
  union : ∀ W ⊆ B, #W < l → ⋃₀ W ∈ B

/-- An ideal of the field B closed under unions of fewer than l members. -/
structure IsIdeal (l : Cardinal.{u}) (B I : Set (Set X)) : Prop where
  sub : I ⊆ B
  down : ∀ A ∈ I, ∀ C ∈ B, C ⊆ A → C ∈ I
  union : ∀ W ⊆ I, #W < l → ⋃₀ W ∈ I

/-- The quotient of B by I is c-c.c.: families of positive sets with pairwise small intersections have size
below c. -/
def ChainCond (c : Cardinal.{u}) (B I : Set (Set X)) : Prop :=
  ∀ W ⊆ B \ I, (∀ A ∈ W, ∀ C ∈ W, A ≠ C → A ∩ C ∈ I) → #W < c

/-- D is a dense set of positive sets for inclusion modulo I. -/
def IsDense (B I D : Set (Set X)) : Prop :=
  D ⊆ B \ I ∧ ∀ A ∈ B \ I, ∃ C ∈ D, C \ A ∈ I

/-- The members of B containing x form a filter of positive sets, for inclusion modulo I, which meets every
dense set. -/
def IsGeneric (B I : Set (Set X)) (x : X) : Prop :=
  (∀ A ∈ B, x ∈ A → A ∉ I) ∧ (∀ A ∈ B, ∀ C ∈ B, x ∈ A → A \ C ∈ I → x ∈ C) ∧
    (∀ A ∈ B, ∀ C ∈ B, x ∈ A → x ∈ C → A ∩ C ∈ B \ I) ∧ ∀ D, IsDense B I D → ∃ A ∈ D, x ∈ A

theorem main : ∀ (X : Type u) (c l : Cardinal.{u}) (B : Set (Set X)), c.IsRegular → c < l → IsField l B →
    (∀ I, IsIdeal l B I → ChainCond c B I → ∀ x, IsGeneric B I x ↔ ∀ A ∈ I, x ∉ A) ∧
    ∀ Y : Set X,
      (∃ F : Set (Set X) → Set (Set X), ∀ W ⊆ B, #W < l →
        F W ⊆ W ∧ #(F W) < c ∧ ∀ x ∈ Y, x ∈ ⋃₀ W → x ∈ ⋃₀ F W) ↔
      ∃ I, IsIdeal l B I ∧ ChainCond c B I ∧ ∀ x ∈ Y, IsGeneric B I x := by
  sorry

end OMA.S_mo_356597
