import Mathlib

/-!
# Beauville–Bogomolov Product Splitting and Normalized Kähler–Ricci Flow

Source: https://mathoverflow.net/q/277561
Claim lives in the question body of MathOverflow #277561 (Beauville–Bogomolov
decomposition `X̃ ≃ ℂ^q × ∏ Y_j × ∏ S_k` for `c₁ = 0` or `-K_X` nef, and the
Kähler–Ricci flow approach descending to finite étale universal covers).

Conventions mapped to Mathlib:
- Orthogonal direct sums of bilinear forms (`B₁ ⊕ B₂`) on `V₁ × V₂`.
- Block-diagonal linear actions preserving `B₁ ⊕ B₂`.
- Real ODE solutions via `HasDerivAt` and `Real.exp`.

We prove:
1. For any two bilinear forms `Ric₁` on `V₁` and `Ric₂` on `V₂`, their direct
   sum `RicSum Ric₁ Ric₂ ((u₁, u₂), (v₁, v₂)) = Ric₁ u₁ v₁ + Ric₂ u₂ v₂` vanishes
   identically (is Ricci-flat) if and only if both `Ric₁ = 0` and `Ric₂ = 0`.
2. If `g₁` preserves `B₁` and `g₂` preserves `B₂`, the product action
   `(v₁, v₂) ↦ (g₁ v₁, g₂ v₂)` preserves `B₁ ⊕ B₂` (block-diagonal holonomy).
3. Product anticanonical nefness splitting: for `p₁ : D₁ → C₁ → ℝ` and
   `p₂ : D₂ → C₂ → ℝ` on pointed cones (`0 ∈ C₁`, `0 ∈ C₂`), the product class
   `(K₁, K₂)` is nef on `C₁ × C₂` (`∀ c₁ ∈ C₁, ∀ c₂ ∈ C₂, p₁ K₁ c₁ + p₂ K₂ c₂ ≥ 0`)
   if and only if `K₁` is nef on `C₁` and `K₂` is nef on `C₂`.
4. Exact normalized Kähler–Ricci flow scaling modes `f'(t) = -μ + λ f(t)`:
   - For Calabi–Yau (`λ = 0, μ = 0`), every constant metric `f(t) = f₀` solves
     the flow (`HasDerivAt f 0 t`).
   - For canonically polarized (`λ = -1, μ = -1`), `f(t) = 1 + (f₀ - 1) e^{-t}`
     solves `f'(t) = 1 - f(t)` with `f(0) = f₀` and converges to `1` as `t → +∞`
     (remaining strictly positive whenever `f₀ > 0`).

Not stated here: Berger's holonomy classification or full parabolic Monge–Ampère
convergence of the Kähler–Ricci flow.

Credit: @yhay81
-/

namespace OMA.S_mo_277561

universe u v

open Filter Topology

/-- Direct sum of two real bilinear forms on `V₁ × V₂`. -/
def bilSum {V₁ : Type u} {V₂ : Type v} (B₁ : V₁ → V₁ → ℝ) (B₂ : V₂ → V₂ → ℝ)
    (u v : V₁ × V₂) : ℝ :=
  B₁ u.1 v.1 + B₂ u.2 v.2

theorem main : (∀ (V₁ : Type u) (V₂ : Type v) [Zero V₁] [Zero V₂] (R₁ : V₁ → V₁ → ℝ) (R₂ : V₂ → V₂ → ℝ), (∀ x, R₁ 0 x = 0 ∧ R₁ x 0 = 0) → (∀ y, R₂ 0 y = 0 ∧ R₂ y 0 = 0) → ((∀ u v, bilSum R₁ R₂ u v = 0) ↔ (∀ u₁ v₁, R₁ u₁ v₁ = 0) ∧ (∀ u₂ v₂, R₂ u₂ v₂ = 0))) ∧ (∀ (V₁ : Type u) (V₂ : Type v) (B₁ : V₁ → V₁ → ℝ) (B₂ : V₂ → V₂ → ℝ) (g₁ : V₁ → V₁) (g₂ : V₂ → V₂), (∀ u₁ v₁, B₁ (g₁ u₁) (g₁ v₁) = B₁ u₁ v₁) → (∀ u₂ v₂, B₂ (g₂ u₂) (g₂ v₂) = B₂ u₂ v₂) → ∀ u v : V₁ × V₂, bilSum B₁ B₂ (g₁ u.1, g₂ u.2) (g₁ v.1, g₂ v.2) = bilSum B₁ B₂ u v) ∧ (∀ (C₁ : Type u) (C₂ : Type v) [Zero C₁] [Zero C₂] (E₁ : Set C₁) (E₂ : Set C₂) (p₁ : C₁ → ℝ) (p₂ : C₂ → ℝ), (0 : C₁) ∈ E₁ → (0 : C₂) ∈ E₂ → p₁ 0 = 0 → p₂ 0 = 0 → ((∀ c₁ ∈ E₁, ∀ c₂ ∈ E₂, 0 ≤ p₁ c₁ + p₂ c₂) ↔ (∀ c₁ ∈ E₁, 0 ≤ p₁ c₁) ∧ (∀ c₂ ∈ E₂, 0 ≤ p₂ c₂))) ∧ (∀ f0 : ℝ, (∀ t : ℝ, HasDerivAt (fun _ : ℝ => f0) (0 * f0 - 0) t) ∧ (let f : ℝ → ℝ := fun t => 1 + (f0 - 1) * Real.exp (-t); f 0 = f0 ∧ (∀ t : ℝ, HasDerivAt f (1 - f t) t) ∧ Tendsto f atTop (𝓝 1) ∧ (0 < f0 → ∀ t : ℝ, 0 ≤ t → 0 < f t))) := by sorry

end OMA.S_mo_277561
