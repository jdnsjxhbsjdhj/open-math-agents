import Mathlib

/-!
# What the index of an M-P-expression is for

Source: https://mathoverflow.net/questions/423517

The question asks for the purpose of the expressions M^{<xi}-P_m in the ordinal notations of Rathjen and Stegert, beyond
saying how indescribable a cardinal is (the index m). `main` isolates the role of the second index xi, in an abstract form.
A set of formulas is a set `Γ` of predicates on pairs (an ordinal π, a subset of π), such as the predicates given by the
Pi^1_m formulas over V_π. A cardinal κ is `Γ`-indescribable on X if each φ in `Γ` which holds at κ with a parameter A
holds with the same parameter at some π < κ in X. Then M^0 = P is a given class and M^ξ consists of the κ in P which are
indescribable on M^β for all β < ξ.
(1) The classes decrease, and κ in M^ξ implies ξ ≤ κ.
(2) An instance β < ξ of the expression supplies the value of a collapsing function: if κ is in M^ξ and φ holds at κ then
the least π in M^β at which φ holds is below κ and has degree exactly β, i.e. it is not in M^(β+1).
(3) The index m is not enough: if κ is indescribable for a stronger set `Δ` (one able to express φ and π in M^β, as
Pi^1_(m+1) formulas do for Pi^1_m) then κ is in M^ξ for all ξ ≤ κ, and below κ every degree β < κ occurs exactly.
-/

namespace OMA.S_mo_423517

/-- `κ` is `Γ`-indescribable on `X`. The parameter `A` is cut down to the ordinal under consideration. -/
def Indescribable (Γ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (X : Set Ordinal.{0}) (κ : Ordinal.{0}) : Prop :=
  ∀ φ ∈ Γ, ∀ A : Set Ordinal.{0}, φ κ (A ∩ Set.Iio κ) → ∃ π ∈ X, π < κ ∧ φ π (A ∩ Set.Iio π)

/-- The class `M^ξ`: the elements of `P` which are `Γ`-indescribable on `M^β` for each `β < ξ`. -/
def M (Γ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (P : Set Ordinal.{0}) (ξ : Ordinal.{0}) : Set Ordinal.{0} :=
  {κ | κ ∈ P ∧ ∀ β, ∀ _h : β < ξ, Indescribable Γ (M Γ P β) κ}
termination_by ξ
decreasing_by exact _h

/-- The formulas of `Δ` can express, on `P`, the conjunction of `β < π`, a formula of `Γ`, and `π ∈ M^β`. -/
def Expresses (Γ Δ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (P : Set Ordinal.{0}) : Prop :=
  ∀ φ ∈ Γ, ∀ (A : Set Ordinal.{0}) (β : Ordinal.{0}), ∃ ψ ∈ Δ, ∃ B : Set Ordinal.{0},
    ∀ π ∈ P, ψ π (B ∩ Set.Iio π) ↔ β < π ∧ φ π (A ∩ Set.Iio π) ∧ π ∈ M Γ P β

theorem main : ∀ (Γ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop)) (P : Set Ordinal.{0}),
    (fun _ _ => True) ∈ Γ →
    (M Γ P 0 = P ∧ (∀ β ξ, β ≤ ξ → M Γ P ξ ⊆ M Γ P β) ∧ ∀ ξ, ∀ κ ∈ M Γ P ξ, ξ ≤ κ) ∧
    (∀ β ξ, β < ξ → ∀ κ ∈ M Γ P ξ, ∀ φ ∈ Γ, ∀ A : Set Ordinal.{0}, φ κ (A ∩ Set.Iio κ) →
      ∃ π, IsLeast {ρ | ρ ∈ M Γ P β ∧ φ ρ (A ∩ Set.Iio ρ)} π ∧ π < κ ∧ π ∉ M Γ P (Order.succ β)) ∧
    (∀ Δ : Set (Ordinal.{0} → Set Ordinal.{0} → Prop), Expresses Γ Δ P →
      ∀ κ ∈ P, Indescribable Δ P κ →
        (∀ ξ ≤ κ, κ ∈ M Γ P ξ) ∧ ∀ β < κ, ∃ π < κ, π ∈ M Γ P β ∧ π ∉ M Γ P (Order.succ β)) := by
  sorry

end OMA.S_mo_423517
