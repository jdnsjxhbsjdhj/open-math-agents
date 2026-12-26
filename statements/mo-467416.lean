import Mathlib

/-!
# Vopenka forcing: finite sequences of reals are generic for ordinal definable dense sets

Source: https://mathoverflow.net/questions/467416
Credit: @Kay0k1

The post asks which forcing construction in M = HOD of a determinacy model N gives back N, and suggests
to add appropriate sets in omega steps and to take a direct limit.  A forcing of this kind which works in
every model of set theory, with no fine structure, is Vopenka's: for an ordinal definable set X, the
conditions are the nonempty ordinal definable subsets of X, ordered by inclusion.  This file proves its
basic properties, and that the posets for the finite powers of the set of reals form a tower of
projections, along which the generic filters of a sequence of reals cohere.

OD is Jech's definition of ordinal definability: the closure of the sets V_a, a an ordinal, under the
ten Goedel operations.  Reals are subsets of V_omega.

1. For x in X the filter G(x) = {A : x in A} is generic: it contains each condition or its complement in
   X, and it meets every dense set of conditions which is ordinal definable.  Each condition belongs to
   some G(x).
2. If X consists of reals, x is recovered from G(x) as the set of all a in V_omega such that some A in
   G(x) has all its members y with a in y.
3. The domain map from conditions for X x Y to conditions for X is a projection of forcings: if q is a
   condition contained in dom(P), some condition R contained in P has dom(R) = q.  It maps G(x, y) onto
   G(x).
4. The set of n-tuples of reals is ordinal definable for each n, so for each infinite sequence s of reals
   the filters G_n of its initial segments are generic for the n-th poset, G_n is the projection of
   G_(n+1), and each condition for n + 1 is met by an extension of any given point of its projection.

Scope: genericity is over ordinal definable dense sets.  To view the posets and dense sets as elements
of HOD one replaces ordinal definable subsets of X by ordinals, using the definable well-order of OD; this
coding is not formalized.  Determinacy, fine structure, the model obtained from the direct limit, and the
position of the least measurable cardinal are not formalized either.
-/

namespace OMA.S_mo_467416

open ZFSet

universe u

/-- Ordinal definable sets: the closure of the sets V_a under the ten Goedel operations. -/
inductive OD : ZFSet.{u} → Prop
  | level (a : Ordinal.{u}) : OD (vonNeumann a)
  | pair {x y} : OD x → OD y → OD {x, y}
  | prod {x y} : OD x → OD y → OD (ZFSet.prod x y)
  | eps {x y z} : OD x → OD y →
      (∀ w, w ∈ z ↔ ∃ u ∈ x, ∃ v ∈ y, w = ZFSet.pair u v ∧ u ∈ v) → OD z
  | diff {x y} : OD x → OD y → OD (x \ y)
  | inter {x y} : OD x → OD y → OD (x ∩ y)
  | union {x} : OD x → OD (⋃₀ x : ZFSet)
  | dom {x z} : OD x → (∀ w, w ∈ z ↔ ∃ v, ZFSet.pair w v ∈ x) → OD z
  | swap {x z} : OD x → (∀ w, w ∈ z ↔ ∃ u v, w = ZFSet.pair u v ∧ ZFSet.pair v u ∈ x) → OD z
  | perm {x z} : OD x → (∀ w, w ∈ z ↔ ∃ a b c, w = ZFSet.pair (ZFSet.pair a b) c ∧
      ZFSet.pair (ZFSet.pair a c) b ∈ x) → OD z
  | rot {x z} : OD x → (∀ w, w ∈ z ↔ ∃ a b c, w = ZFSet.pair (ZFSet.pair a b) c ∧
      ZFSet.pair (ZFSet.pair b c) a ∈ x) → OD z

/-- The domain of a relation. -/
noncomputable def dom (x : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ (⋃₀ x : ZFSet) : ZFSet).sep fun a => ∃ b, ZFSet.pair a b ∈ x

/-- Conditions of the Vopenka forcing for X. -/
def Cond (X A : ZFSet.{u}) : Prop := OD A ∧ A ⊆ X ∧ A.Nonempty

/-- The filter given by x. -/
def G (X x : ZFSet.{u}) : Set ZFSet.{u} := {A | Cond X A ∧ x ∈ A}

/-- D is an ordinal definable dense set of conditions. -/
def IsDense (X D : ZFSet.{u}) : Prop :=
  OD D ∧ (∀ A ∈ D, Cond X A) ∧ ∀ A, Cond X A → ∃ B ∈ D, B ⊆ A

/-- F is an ultrafilter on the conditions for X which meets all ordinal definable dense sets. -/
def IsGeneric (X : ZFSet.{u}) (F : Set ZFSet.{u}) : Prop :=
  (∀ A ∈ F, Cond X A) ∧ X ∈ F ∧ (∀ A ∈ F, ∀ B, Cond X B → A ⊆ B → B ∈ F) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) ∧ (∀ A, Cond X A → A ∈ F ∨ X \ A ∈ F) ∧
  ∀ D, IsDense X D → ∃ A ∈ D, A ∈ F

/-- The set of reals: subsets of V_omega. -/
noncomputable def Rl : ZFSet.{u} := powerset (vonNeumann Ordinal.omega0)

/-- The set of n-tuples of reals. -/
noncomputable def RlPow : ℕ → ZFSet.{u}
  | 0 => {∅}
  | n + 1 => ZFSet.prod (RlPow n) Rl

/-- The initial segment of length n of the sequence s, as a tuple. -/
noncomputable def tup (s : ℕ → ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => ZFSet.pair (tup s n) (s n)

theorem main :
    -- (1) points are generic
    (∀ X : ZFSet.{u}, OD X → (∀ x ∈ X, IsGeneric X (G X x)) ∧ ∀ A, Cond X A → ∃ x ∈ X, A ∈ G X x) ∧
    -- (2) a real is recovered from its filter
    (∀ X : ZFSet.{u}, OD X → X ⊆ Rl → ∀ x ∈ X, ∀ a,
      a ∈ x ↔ a ∈ vonNeumann Ordinal.omega0 ∧ ∃ A ∈ G X x, ∀ y ∈ A, a ∈ y) ∧
    -- (3) projections
    (∀ X Y : ZFSet.{u}, OD X → OD Y →
      (∀ P, Cond (ZFSet.prod X Y) P → Cond X (dom P) ∧
        ∀ q, Cond X q → q ⊆ dom P → ∃ R, Cond (ZFSet.prod X Y) R ∧ R ⊆ P ∧ dom R = q) ∧
      ∀ x ∈ X, ∀ y ∈ Y, dom '' G (ZFSet.prod X Y) (ZFSet.pair x y) = G X x) ∧
    -- (4) the tower of finite powers of the reals
    (∀ n, OD (RlPow.{u} n)) ∧
    (∀ s : ℕ → ZFSet.{u}, (∀ n, s n ∈ Rl) → ∀ n, IsGeneric (RlPow n) (G (RlPow n) (tup s n)) ∧
      dom '' G (RlPow (n + 1)) (tup s (n + 1)) = G (RlPow n) (tup s n)) ∧
    ∀ (n : ℕ) (P t : ZFSet.{u}), Cond (RlPow (n + 1)) P → t ∈ dom P →
      ∃ y ∈ Rl, P ∈ G (RlPow (n + 1)) (ZFSet.pair t y) := by
  sorry

end OMA.S_mo_467416
