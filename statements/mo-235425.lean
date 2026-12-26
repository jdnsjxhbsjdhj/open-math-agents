import Mathlib

/-!
# Heights of admissible sets that contain a level of the cumulative hierarchy

Source: https://mathoverflow.net/questions/235425
Credit: @Kay0k1

The post asks under what conditions on alpha and beta there is an admissible set A of height alpha
that contains V_beta, and what large cardinal properties a cardinal kappa can have if V_kappa belongs
to an admissible set of small height above kappa. The theorem gives the following conditions in ZFC.
1. If V_(gamma + 4) belongs to an admissible set of height alpha, then alpha is at least the successor
   cardinal of the size of V_gamma.
2. Let theta be an uncountable regular cardinal above the size of V_beta. Then theta is the height of
   an admissible set that contains V_beta, and so are all members of a club of ordinals below theta.
3. For an infinite cardinal kappa there is an admissible set of height below kappa^+ that contains
   V_kappa if and only if V_kappa has size kappa. This holds for every inaccessible kappa, and then
   the heights below kappa^+ include a club of kappa^+.

Conventions. Sets are elements of ZFSet, the Lean model of ZFC in a fixed universe. An admissible set
is a nonempty transitive model of Kripke-Platek set theory. The truth of a Delta_0 formula with
parameters in a transitive set does not depend on whether it is evaluated in that set or in the
universe, so Delta_0 formulas are evaluated in the universe.
-/

namespace OMA.S_mo_235425

open Cardinal Ordinal ZFSet

universe u

/-- Formulas of set theory with bounded quantifiers only. Variables are de Bruijn indices, and
`ball j p` stands for: for all `x` in the set with index `j`, `p` holds with `x` as new variable 0. -/
inductive Fm : Type
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (p : Fm)
  | and (p q : Fm)
  | ball (j : ℕ) (p : Fm)

/-- The value of the variable `i` under the list `l`. Unused variables have the value `∅`. -/
noncomputable def get (l : List ZFSet.{u}) (i : ℕ) : ZFSet.{u} := l.getD i ∅

/-- Truth of a formula under an assignment. -/
def holds : Fm → List ZFSet.{u} → Prop
  | .mem i j, l => get l i ∈ get l j
  | .eq i j, l => get l i = get l j
  | .neg p, l => ¬ holds p l
  | .and p q, l => holds p l ∧ holds q l
  | .ball j p, l => ∀ x ∈ get l j, holds p (x :: l)

/-- `A` is an admissible set: a nonempty transitive set closed under pairs and unions, with
separation and collection for formulas with bounded quantifiers and parameters in `A`. -/
structure Admissible (A : ZFSet.{u}) : Prop where
  nonempty : ∃ x, x ∈ A
  trans : A.IsTransitive
  pair : ∀ x ∈ A, ∀ y ∈ A, ({x, y} : ZFSet.{u}) ∈ A
  union : ∀ x ∈ A, ZFSet.sUnion x ∈ A
  sep : ∀ (p : Fm) (l : List ZFSet.{u}), (∀ y ∈ l, y ∈ A) → ∀ a ∈ A,
    ∃ b ∈ A, ∀ x, x ∈ b ↔ x ∈ a ∧ holds p (x :: l)
  coll : ∀ (p : Fm) (l : List ZFSet.{u}), (∀ y ∈ l, y ∈ A) → ∀ a ∈ A,
    (∀ x ∈ a, ∃ y ∈ A, holds p (x :: y :: l)) →
      ∃ b ∈ A, ∀ x ∈ a, ∃ y ∈ b, holds p (x :: y :: l)

/-- There is an admissible set of height `α` that contains `V_ β` as an element. The height of `A` is
the set of ordinals that belong to `A`. -/
def IsHeight (β α : Ordinal.{u}) : Prop :=
  ∃ A : ZFSet.{u}, Admissible A ∧ (∀ o : Ordinal.{u}, o.toZFSet ∈ A ↔ o < α) ∧ vonNeumann β ∈ A

/-- `C` is a closed unbounded subset of the ordinal `d`. -/
def ClubIn (d : Ordinal.{u}) (C : Set Ordinal.{u}) : Prop :=
  (∀ a ∈ C, a < d) ∧ (∀ a < d, ∃ b ∈ C, a < b) ∧
    ∀ e < d, e ≠ 0 → (∀ a < e, ∃ b ∈ C, a < b ∧ b < e) → e ∈ C

theorem main :
    (∀ γ α : Ordinal.{u}, IsHeight (γ + 4) α → (Order.succ (vonNeumann γ).card).ord ≤ α) ∧
    (∀ (β : Ordinal.{u}) (θ : Cardinal.{u}), θ.IsRegular → ℵ₀ < θ → (vonNeumann β).card < θ →
      IsHeight β θ.ord ∧ ∃ C, ClubIn θ.ord C ∧ ∀ α ∈ C, IsHeight β α) ∧
    (∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
      ((∃ α < (Order.succ κ).ord, IsHeight κ.ord α) ↔ (vonNeumann κ.ord).card = κ)) ∧
    (∀ κ : Cardinal.{u}, κ.IsInaccessible →
      ∃ C, ClubIn (Order.succ κ).ord C ∧ ∀ α ∈ C, IsHeight κ.ord α) := by
  sorry

end OMA.S_mo_235425
