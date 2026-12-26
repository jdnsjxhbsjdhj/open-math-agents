import Mathlib

/-!
# What the proof-theoretic ordinal of a strong theory can and cannot tell

Source: https://mathoverflow.net/questions/480149

The post asks what is claimed to be the proof-theoretic ordinal of second order arithmetic Z₂, what this means for
an ordinal analysis of ZFC, and what the wider implications are.

This file proves the general facts on such ordinals, for all theories at once. A theory `T` enters only through the
predicate `P e` that `T` proves that the program `e` computes a well-order of the natural numbers. This predicate is
recursively enumerable as `T` has a decidable set of axioms, and it is assumed to be sound: programs with `P e` do compute
well-orders. The ordinal of `T` is the supremum of the order types of these well-orders.
-/

namespace OMA.S_mo_480149

open Nat.Partrec (Code)

/-- The relation computed by the program `e`: it holds for `a, b` if the output for the pair `(a, b)` is 1. -/
def rel (e : Code) (a b : ℕ) : Prop := 1 ∈ e.eval (Nat.pair a b)

/-- `e` always halts and computes a well-order of the natural numbers. -/
def IsComputableWO (e : Code) : Prop := (∀ n, (e.eval n).Dom) ∧ IsWellOrder ℕ (rel e)

open Classical in
/-- The order type of the well-order computed by `e`. -/
noncomputable def otype (e : Code) : Ordinal.{0} :=
  if h : IsWellOrder ℕ (rel e) then @Ordinal.type ℕ (rel e) h else 0

/-- The proof-theoretic ordinal: the supremum of the order types of the well-orders in `P`. -/
noncomputable def ordinalOf (P : Code → Prop) : Ordinal.{0} := ⨆ e : {e // P e}, otype e.1

/-- The ordinal of Church and Kleene: the supremum of the order types of all computable well-orders. -/
noncomputable def omegaCK : Ordinal.{0} := ordinalOf IsComputableWO

theorem main :
    -- for a sound theory `T`, with its provable well-orders `P`
    (∀ P : Code → Prop, REPred P → (∀ e, P e → IsComputableWO e) →
      -- 1. its ordinal is less than the ordinal of Church and Kleene
      ordinalOf P < omegaCK ∧
      ∃ e, IsComputableWO e ∧
        -- 2. there is a computable well-order `e` in which the ordinal of `T` is the order type of
        -- the part below some element, that is a computable system of notations of exactly the right length
        (∃ (h : IsWellOrder ℕ (rel e)) (a : ℕ), @Ordinal.typein ℕ (rel e) h a = ordinalOf P) ∧
        -- 3. `T` does not prove that `e` is a well-order, and each sound theory that proves this has a larger ordinal
        ¬ P e ∧ ∀ Q : Code → Prop, (∀ d, Q d → IsComputableWO d) → Q e → ordinalOf P < ordinalOf Q) ∧
    -- 4. a stronger sound theory has at least the same ordinal
    (∀ P Q : Code → Prop, (∀ e, P e → Q e) → (∀ e, Q e → IsComputableWO e) → ordinalOf P ≤ ordinalOf Q) ∧
    -- 5. there is no recursive enumeration of all computable well-orders, so no theory proves all of them
    ¬ REPred IsComputableWO := by
  sorry

end OMA.S_mo_480149
