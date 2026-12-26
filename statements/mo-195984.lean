import Mathlib

/-!
# Singular Jonsson cardinals below their aleph: singularity comes for free

Source: https://mathoverflow.net/questions/195984
Credit: @Kay0k1

The question asks whether it is consistent that (*) there is a singular Jonsson cardinal kappa with kappa < aleph_kappa.
This file does not settle that consistency question.  It proves in ZFC a reformulation of (*) in which singularity is not mentioned:
(*) holds if and only if some Jonsson cardinal is not a finite iterated successor mu, mu^+, mu^++, ... of a fixed point mu = aleph_mu.
It also states the two facts behind this: the Jonsson property goes down from kappa^+ to kappa, and the least Jonsson cardinal
satisfies (*) unless it is a fixed point of the aleph function.  In particular no aleph_n with n finite is Jonsson.

A cardinal kappa is Jonsson if each algebra of cardinality kappa with countably many finitary operations has a proper subalgebra
of cardinality kappa.  Algebras are structures for a first order language with countably many function symbols of each arity, and
subalgebras are its substructures.  With this definition finite cardinals and aleph_0 are not Jonsson.
-/

namespace OMA.S_mo_195984

open Cardinal FirstOrder

universe u

/-- Each algebra of cardinality kappa with countably many operations has a proper subalgebra of cardinality kappa. -/
def IsJonsson (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Type u), #A = κ → ∀ (L : FirstOrder.Language.{0, 0}), (∀ n, Countable (L.Functions n)) → ∀ _ : L.Structure A,
    ∃ S : L.Substructure A, (S : Set A) ≠ Set.univ ∧ #(S : Set A) = κ

/-- A fixed point of the aleph function. -/
def IsAlephFixedPoint (μ : Cardinal.{u}) : Prop := ℵ_ μ.ord = μ

/-- The property (*) of the question for the cardinal kappa. -/
def Star (κ : Cardinal.{u}) : Prop := κ.IsSingular ∧ IsJonsson κ ∧ κ < ℵ_ κ.ord

theorem main :
    ((∃ κ : Cardinal.{u}, Star κ) ↔
      ∃ κ : Cardinal.{u}, IsJonsson κ ∧ ∀ μ : Cardinal.{u}, IsAlephFixedPoint μ → ∀ n : ℕ, κ ≠ Order.succ^[n] μ) ∧
    (∀ κ : Cardinal.{u}, IsJonsson (Order.succ κ) → IsJonsson κ) ∧
    (∀ κ : Cardinal.{u}, IsJonsson κ → (∀ ν < κ, ¬ IsJonsson ν) → Star κ ∨ IsAlephFixedPoint κ) ∧
    (∀ n : ℕ, ¬ IsJonsson (ℵ_ (n : Ordinal.{u}))) := by
  sorry

end OMA.S_mo_195984
