import Mathlib

/-!
# Which cardinals give a Solovay-like model with all reals in bounded stages

Source: https://mathoverflow.net/questions/351913
Credit: @Kay0k1

The post takes a large enough limit cardinal k, collapses all ordinals below k to be countable without
collapsing k itself, and asks about the theory of the reals of the resulting Solovay-like model.  The
analysis of such a model rests on the capturing property: each real of the extension already lies in
the extension by the collapse of the ordinals below some a < k.

This file determines when the capturing property holds for the whole extension by the finite support
collapse Col(omega, < k), for uncountable k, working with names for reals:

1. If k is regular, each name r for a real is equal, forced by the empty condition, to a name for the
   collapse below some a < k.
2. If k is singular, there is one name r for a real such that no condition forces r to be equal to a name
   for the collapse below any a < k.

So for a limit of large cardinals which is singular, for instance the supremum of the first omega
measurable or Ramsey cardinals, L(R) has to be formed with the reals of the bounded stages (the symmetric
reals) and not with all reals of the generic extension, and for regular k the two are the same.

A condition is a finite set of triples (a, n, b), meaning that the generic surjection from omega to a
sends n to b < a.  The index type I is k with its well-order.
-/

namespace OMA.S_mo_351913

open Cardinal

universe u

/-- Conditions of Col(omega, < I): finite sets of triples (a, n, b) with b < a which are functional in
(a, n).  A condition q is stronger than p if q contains p. -/
def Cond (I : Type u) [LinearOrder I] : Set (Finset (I × ℕ × I)) :=
  {p | (∀ x ∈ p, x.2.2 < x.1) ∧ ∀ x ∈ p, ∀ y ∈ p, x.1 = y.1 → x.2.1 = y.2.1 → x.2.2 = y.2.2}

/-- The conditions of the collapse of the ordinals below a. -/
def Stage {I : Type u} [LinearOrder I] (a : I) : Set (Finset (I × ℕ × I)) :=
  {p ∈ Cond I | ∀ x ∈ p, x.1 < a}

/-- r is a name for a real, an element of 2^omega, for the forcing with conditions C (all conditions, or
those of a stage).  Here r n b is the set of conditions of C which decide the n-th digit to be b. -/
structure IsRealName {I : Type u} [LinearOrder I] [DecidableEq I] (C : Set (Finset (I × ℕ × I)))
    (r : ℕ → Bool → Set (Finset (I × ℕ × I))) : Prop where
  sub : ∀ n b, r n b ⊆ C
  mono : ∀ n b, ∀ p ∈ r n b, ∀ q ∈ C, p ⊆ q → q ∈ r n b
  dense : ∀ n, ∀ p ∈ C, ∃ q, p ⊆ q ∧ ∃ b, q ∈ r n b
  coherent : ∀ n b b', ∀ p ∈ r n b, ∀ q ∈ r n b', p ∪ q ∈ Cond I → b = b'

/-- The empty condition forces the names r and s to be equal: compatible conditions never decide
different digits. -/
def ForcedEq {I : Type u} [LinearOrder I] [DecidableEq I] (r s : ℕ → Bool → Set (Finset (I × ℕ × I))) :
    Prop :=
  ∀ n b b', ∀ p ∈ r n b, ∀ q ∈ s n b', p ∪ q ∈ Cond I → b = b'

/-- No condition forces r and s to be equal: each p has an extension q which decides some digit of r and
of s differently. -/
def ForcedNe {I : Type u} [LinearOrder I] (r s : ℕ → Bool → Set (Finset (I × ℕ × I))) : Prop :=
  ∀ p ∈ Cond I, ∃ q ∈ Cond I, p ⊆ q ∧ ∃ n b, q ∈ r n b ∧ ∃ t ∈ s n (!b), t ⊆ q

theorem main : ∀ k : Cardinal.{u}, ℵ₀ < k → ∀ [DecidableEq k.ord.ToType],
    (k.IsRegular → ∀ r, IsRealName (Cond k.ord.ToType) r →
      ∃ (a : k.ord.ToType) (s : _), IsRealName (Stage a) s ∧ ForcedEq r s) ∧
    (¬ k.IsRegular → ∃ r, IsRealName (Cond k.ord.ToType) r ∧
      ∀ (a : k.ord.ToType) (s : _), IsRealName (Stage a) s → ForcedNe r s) := by
  sorry

end OMA.S_mo_351913
