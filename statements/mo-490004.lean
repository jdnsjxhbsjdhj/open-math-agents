import Mathlib

/-!
Source: https://mathoverflow.net/questions/490004
Credit: @Kay0k1

Gap-two Chang reflection implies the gap-one reflections at both adjacent levels.
From (mu++, mu) reflecting to (nu++, nu) the reflecting set can be taken with exactly nu+ points below mu+,
giving (mu++, mu+) to (nu++, nu+) and (mu+, mu) to (nu+, nu).
-/

namespace OMA.S_mo_490004

open Cardinal

def Closed {K : Type} (a : ℕ → ℕ) (f : ∀ i, (Fin (a i) → K) → K) (X : Set K) : Prop :=
  ∀ i (v : Fin (a i) → K), (∀ j, v j ∈ X) → f i v ∈ X

def Chang (K : Type) (M : Set K) (lam nu : Cardinal.{0}) : Prop :=
  ∀ (a : ℕ → ℕ) (f : ∀ i, (Fin (a i) → K) → K),
    ∃ X : Set K, Closed a f X ∧ Cardinal.mk X = lam ∧ Cardinal.mk (X ∩ M : Set K) = nu

theorem main :
    ∀ (K : Type) [LinearOrder K] [WellFoundedLT K] (M0 M1 : Set K) (μ ν : Cardinal.{0}),
      Cardinal.mk K = Order.succ (Order.succ μ) →
      Cardinal.mk M1 = Order.succ μ →
      Cardinal.mk M0 = μ → aleph0 ≤ μ →
      M0 ⊆ M1 →
      (∀ b : K, Cardinal.mk (Set.Iio b) ≤ Order.succ μ) →
      (∀ b ∈ M1, Cardinal.mk (Set.Iio b) ≤ μ) →
      Chang K M0 (Order.succ (Order.succ ν)) ν →
      (∀ (a : ℕ → ℕ) (f : ∀ i, (Fin (a i) → K) → K), ∃ X : Set K, Closed a f X ∧
        Cardinal.mk X = Order.succ (Order.succ ν) ∧
        Cardinal.mk (X ∩ M1 : Set K) = Order.succ ν ∧
        Cardinal.mk (X ∩ M0 : Set K) = ν) ∧
      Chang K M1 (Order.succ (Order.succ ν)) (Order.succ ν) ∧
      Chang M1 {x : M1 | x.1 ∈ M0} (Order.succ ν) ν := by
  sorry

end OMA.S_mo_490004
