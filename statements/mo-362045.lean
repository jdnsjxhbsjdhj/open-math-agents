import Mathlib

/-!
# Iwasawa `μ`- and `λ`-Invariants and Asymptotic Growth Formula

Source: https://mathoverflow.net/questions/362045 (question body on elementary
`Λ`-modules `⨁ Λ / (p^{μ_i}) ⊕ ⨁ Λ / (f_j^{e_j})` in Iwasawa theory).

This statement formalizes two exact quantitative pillars:
1. **Additivity of `μ` and `λ` invariants across direct sums:** for finite
   exponent lists `μ₁ : Fin r₁ → ℕ`, `μ₂ : Fin r₂ → ℕ` and distinguished-factor
   degree/exponent pairs `(d₁, e₁)`, `(d₂, e₂)`, the total invariants
   `∑ μ_i` and `∑ e_j * d_j` are additive over `Fin r₁ ⊕ Fin r₂` and
   `Fin s₁ ⊕ Fin s₂`.
2. **Iwasawa class-number exponent asymptotics:** for any `p μ lam ν n₀ : ℕ`
   with `2 ≤ p` and sequence `e : ℕ → ℕ` satisfying
   `∀ n ≥ n₀, e n = μ * p ^ n + lam * n + ν`, we have:
   - `∀ n ≥ n₀, e (n + 1) - e n = μ * (p - 1) * p ^ n + lam`,
   - `Filter.Tendsto (fun n ↦ (e n : ℝ) / (p : ℝ) ^ n) Filter.atTop (nhds (μ : ℝ))`, and
   - `(μ = 0 ∧ lam = 0) ↔ ∀ n ≥ n₀, e n = ν`.

What is not formalized: the structure theorem for finitely generated torsion
`Λ`-modules up to pseudo-isomorphism or Iwasawa's theorem for `ℤ_p`-extensions.

Credit: @yhay81
-/

namespace OMA.S_mo_362045

theorem main : (∀ (r₁ r₂ s₁ s₂ : ℕ) (μ₁ : Fin r₁ → ℕ) (μ₂ : Fin r₂ → ℕ) (d₁ e₁ : Fin s₁ → ℕ) (d₂ e₂ : Fin s₂ → ℕ), (∑ i : Fin r₁ ⊕ Fin r₂, Sum.elim μ₁ μ₂ i) = (∑ i : Fin r₁, μ₁ i) + (∑ i : Fin r₂, μ₂ i) ∧ (∑ j : Fin s₁ ⊕ Fin s₂, Sum.elim e₁ e₂ j * Sum.elim d₁ d₂ j) = (∑ j : Fin s₁, e₁ j * d₁ j) + (∑ j : Fin s₂, e₂ j * d₂ j)) ∧ (∀ (p μ lam ν n₀ : ℕ) (e : ℕ → ℕ), 2 ≤ p → (∀ n : ℕ, n₀ ≤ n → e n = μ * p ^ n + lam * n + ν) → (∀ n : ℕ, n₀ ≤ n → e (n + 1) - e n = μ * (p - 1) * p ^ n + lam) ∧ Filter.Tendsto (fun n : ℕ ↦ (e n : ℝ) / (p : ℝ) ^ n) Filter.atTop (nhds (μ : ℝ)) ∧ ((μ = 0 ∧ lam = 0) ↔ ∀ n : ℕ, n₀ ≤ n → e n = ν)) := by sorry

end OMA.S_mo_362045
