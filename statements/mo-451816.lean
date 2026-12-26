import Mathlib

/-!
# Concatenating all well-orders computable from an oracle

Source: https://mathoverflow.net/questions/451816
Credit: @Kay0k1

The post looks for a simple well-order whose order type is the supremum of the order types of the
recursive ones, and proposes to read recursive as computable by a Turing machine whose oracle is
a well-order of the natural numbers of type alpha. In this reading the theorem gives the most
direct construction. List all well-orders of the natural numbers that are computable from the
oracle w and put them one after the other. The result is a well-order computable from the list,
its order type is exactly the supremum for w, and it carries an explicit cofinal sequence of
type omega. The theorem also shows what the construction costs: neither the list nor
the concatenation is computable from w, the supremum is not attained by a w-computable well-order,
and every w-computable family of well-orders stays strictly below some w-computable one.
-/

namespace OMA.S_mo_451816

/-- The binary relation on the natural numbers coded by `F`. -/
def CRel (F : ℕ → ℕ) (m n : ℕ) : Prop := F (Nat.pair m n) = 1

/-- `F` codes a well-order of the natural numbers. -/
def IsWO (F : ℕ → ℕ) : Prop := IsWellOrder ℕ (CRel F)

/-- `F` codes a well-order of the natural numbers of order type `a`. -/
def HasType (F : ℕ → ℕ) (a : Ordinal.{0}) : Prop :=
  ∃ h : IsWellOrder ℕ (CRel F), @Ordinal.type ℕ (CRel F) h = a

/-- `F` is computable by a Turing machine with oracle `w`. -/
def CompIn (w F : ℕ → ℕ) : Prop := ComputableIn {(fun n => Part.some (w n) : ℕ →. ℕ)} F

/-- The order types of the well-orders of the natural numbers computable from `w`. -/
def types (w : ℕ → ℕ) : Set Ordinal.{0} := {a | ∃ F, CompIn w F ∧ HasType F a}

/-- The `e`-th member of the family of relations coded by `E`. -/
def sec (E : ℕ → ℕ) (e : ℕ) : ℕ → ℕ := fun p => E (Nat.pair e p)

/-- The concatenation of the family `E`: the pair of `e` and `x` stands for the element `x` of
the `e`-th relation, and earlier relations come first. -/
def concat (E : ℕ → ℕ) : ℕ → ℕ := fun p =>
  let u := Nat.unpair (Nat.unpair p).1
  let v := Nat.unpair (Nat.unpair p).2
  if u.1 < v.1 then 1 else if u.1 = v.1 then E (Nat.pair u.1 (Nat.pair u.2 v.2)) else 0

/-- `E` lists exactly the well-orders of the natural numbers computable from `w`. -/
def Lists (w E : ℕ → ℕ) : Prop := ∀ F, (CompIn w F ∧ IsWO F) ↔ ∃ e, F = sec E e

theorem main : ∀ w : ℕ → ℕ,
    (∃ E, Lists w E) ∧
    (∀ E, Lists w E →
      CompIn E (concat E) ∧
      HasType (concat E) (sSup (types w)) ∧
      (∀ d e, d < e → CRel (concat E) (Nat.pair d 0) (Nat.pair e 0)) ∧
      (∀ u, ∃ e, CRel (concat E) u (Nat.pair e 0)) ∧
      ¬ CompIn w E ∧ ¬ CompIn w (concat E)) ∧
    BddAbove (types w) ∧ sSup (types w) ∉ types w ∧
    (∀ E, CompIn w E → (∀ e, IsWO (sec E e)) →
      ∃ a ∈ types w, ∀ e b, HasType (sec E e) b → b < a) := by
  sorry

end OMA.S_mo_451816
