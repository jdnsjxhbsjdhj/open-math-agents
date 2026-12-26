import Mathlib

/-!
# The name for the stage at which the cofinality of the length of an iteration is settled

Source: https://mathoverflow.net/questions/180283
Credit: @Kay0k1

For an iteration of limit length `α` the post asks for a name `ξ` of an ordinal below `α` such that,
if `p` in `P (γ + 1)` forces `ξ = γ`, then `p | γ` forces: the cofinality of `α` is `ω`, or the
cofinality of `α` computed in the extension by `P γ` is still regular uncountable in all extensions
by `P k`, `γ < k < α`.  The theorem gives such a name for every iteration, with no semiproperness
hypothesis and no hypothesis on the support.

Forcing statements are written out in terms of conditions.
* `CofMap p δ α`: `p` forces that there is a nondecreasing map from `δ` to `α` with cofinal range.
  The name of the map is the relation `R q ξ η`, read as: `q` forces that `ξ` is sent to `η`.
* `CofEq p α δ`: `p` forces that the cofinality of `α` is `δ`.
* `RegUnc p δ`: `p` forces that `δ` is regular and uncountable.
* `Iter α P ρ`: the posets `P i`, `i ≤ α`, with restriction maps `ρ i j : P j → P i`, have the
  usual properties of an iteration.
* `Good`: the conclusion asked for in the post, forced by a condition of `P γ`.
* `D γ` is the set of `p` in `P γ` that force `ξ = γ`.
* `Bdd`: a condition of `P α` whose support is bounded below `α`.
-/

namespace OMA.S_mo_180283

open Ordinal

universe u

def CofMap {Q : Type u} [Preorder Q] (p : Q) (δ α : Ordinal.{0}) : Prop :=
  ∃ R : Q → Ordinal.{0} → Ordinal.{0} → Prop,
    (∀ q r ξ η, q ≤ r → R r ξ η → R q ξ η) ∧
    (∀ q ≤ p, ∀ ξ ξ' η η', ξ ≤ ξ' → ξ' < δ → R q ξ η → R q ξ' η' → η ≤ η' ∧ η' < α) ∧
    (∀ ξ < δ, ∀ q ≤ p, ∃ r ≤ q, ∃ η, R r ξ η) ∧
    ∀ β < α, ∀ q ≤ p, ∃ r ≤ q, ∃ ξ < δ, ∃ η, β ≤ η ∧ R r ξ η

def CofEq {Q : Type u} [Preorder Q] (p : Q) (α δ : Ordinal.{0}) : Prop :=
  CofMap p δ α ∧ ∀ δ' < δ, ∀ q ≤ p, ¬ CofMap q δ' α

def RegUnc {Q : Type u} [Preorder Q] (p : Q) (δ : Ordinal.{0}) : Prop :=
  ω < δ ∧ ∀ δ' < δ, ∀ q ≤ p, ¬ CofMap q δ' δ

structure Iter (α : Ordinal.{0}) (P : Ordinal.{0} → Type u) [∀ i, Preorder (P i)]
    (ρ : ∀ i j, P j → P i) : Prop where
  mono : ∀ i j, i ≤ j → j ≤ α → ∀ p q : P j, p ≤ q → ρ i j p ≤ ρ i j q
  id : ∀ i ≤ α, ∀ p : P i, ρ i i p = p
  comp : ∀ i j k, i ≤ j → j ≤ k → k ≤ α → ∀ p : P k, ρ i j (ρ j k p) = ρ i k p
  lift : ∀ i j, i ≤ j → j ≤ α → ∀ (p : P j) (r : P i), r ≤ ρ i j p → ∃ q ≤ p, ρ i j q ≤ r

def Good (α : Ordinal.{0}) (P : Ordinal.{0} → Type u) [∀ i, Preorder (P i)]
    (ρ : ∀ i j, P j → P i) (γ : Ordinal.{0}) (p : P γ) : Prop :=
  ∀ q ≤ p, ∀ δ, CofEq q α δ →
    δ = ω ∨ ∀ k, γ < k → k < α → ∀ r : P k, ρ γ k r ≤ q → RegUnc r δ

def Bdd (α : Ordinal.{0}) (P : Ordinal.{0} → Type u) [∀ i, Preorder (P i)]
    (ρ : ∀ i j, P j → P i) (p : P α) : Prop :=
  ∃ i < α, ∀ k, i ≤ k → k < α → ∀ r : P k, ρ i k r ≤ ρ i α p → ∃ s ≤ p, ρ k α s ≤ r

theorem main :
    ∀ (α : Ordinal.{0}), Order.IsSuccLimit α →
    ∀ (P : Ordinal.{0} → Type u) [∀ i, Preorder (P i)] (ρ : ∀ i j, P j → P i), Iter α P ρ →
    ∃ D : ∀ γ, Set (P γ),
      -- `D` is a name: open sets, and conditions giving different values are incompatible
      (∀ γ < α, ∀ p ∈ D γ, ∀ q ≤ p, q ∈ D γ) ∧
      (∀ γ γ', γ < γ' → γ' < α → ∀ p ∈ D γ, ∀ q ∈ D γ', ∀ r ≤ q, ¬ ρ γ γ' r ≤ p) ∧
      -- the value is defined: each condition of each `P i`, `i < α`, extends to one deciding it
      (∀ i < α, ∀ p : P i, ∃ k γ, i ≤ k ∧ γ ≤ k ∧ k < α ∧
        ∃ q : P k, ρ i k q ≤ p ∧ ρ γ k q ∈ D γ) ∧
      -- the same in `P α`, below conditions of bounded support
      (∀ p : P α, Bdd α P ρ p → ∃ γ < α, ∃ q ≤ p, ρ γ α q ∈ D γ) ∧
      -- the property asked for: if `p` in `P (γ + 1)` forces `ξ = γ` then `p | γ` is as required
      ∀ γ < α, ∀ p : P (γ + 1), (∀ r ≤ p, ∃ s ≤ r, ρ γ (γ + 1) s ∈ D γ) →
        Good α P ρ γ (ρ γ (γ + 1) p) := by
  sorry

end OMA.S_mo_180283
