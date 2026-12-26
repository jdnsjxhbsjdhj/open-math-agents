import Mathlib

/-!
# Convergence of alternating reciprocal power sums of zeta-like zeros

Source: https://mathoverflow.net/questions/126184 (J.G.).
Credit: @n1stal. Formalizes the convergence/divergence dichotomy and asymptotic
expansion from the accepted answer (https://mathoverflow.net/a/517014).

Given upper-half-plane points `ρ n = β n + i γ n` with bounded real parts
`|β n| ≤ B`, nondecreasing positive ordinates `γ n > 0` satisfying the
Riemann-von Mangoldt growth bounds `c₁ (n+2) / log(n+2) ≤ γ n ≤ c₂ (n+2) / log(n+2)`,
define the alternating sequence `μ n = β n + (-1)^n i γ n` and principal powers
`μ n ^ (-s : ℂ)` for real `s > 0`.

1. Conjugate pairing identity: for every `s > 0` and `n`,
   `μ n ^ (-s) + conj(μ n) ^ (-s) = ρ n ^ (-s) + conj(ρ n) ^ (-s)`
   (so `Z₂(s) = Z₁(s)` term by term and `Re(μ n ^ (-s)) = Re(ρ n ^ (-s))`).
2. Explicit asymptotic expansion: for every `s > 0` and `n`,
   `‖μ n ^ (-s) - γ n ^ (-s) * (cos(π s / 2) - i (-1)^n sin(π s / 2))‖ ≤ 3 s |β n| γ n ^ (-(s+1))`.
3. Convergence dichotomy (without assuming RH, i.e., for any bounded `β`):
   - For `s > 1`, `∑ μ n ^ (-s)` converges absolutely (`Summable`).
   - At `s = 1`, `∑ μ n ^ (-1)` converges conditionally (its partial sums converge,
     its norms are not summable, and the non-alternating sum `∑ Im(ρ n ^ (-1))`
     diverges to `-∞`).
   - For `0 < s < 1`, the real part of the partial sums of `∑ μ n ^ (-s)` diverges
     to `+∞`, while the imaginary part — and therefore the termwise difference
     `Z₂₋(s) = ∑ (μ n ^ (-s) - conj(μ n) ^ (-s))` — converges.
-/

namespace OMA.S_mo_126184

open Filter Topology
open scoped BigOperators

/-- Upper-half-plane zero sequence `ρ n = β n + i γ n`. -/
noncomputable def rho (β γ : ℕ → ℝ) (n : ℕ) : ℂ :=
  (β n : ℂ) + (γ n : ℂ) * Complex.I

/-- Alternating sequence `μ n = β n + (-1)^n i γ n`. -/
noncomputable def mu (β γ : ℕ → ℝ) (n : ℕ) : ℂ :=
  (β n : ℂ) + (((-1 : ℝ) ^ n * γ n : ℝ) : ℂ) * Complex.I

/-- Leading asymptotic term `γ n ^ (-s) * (cos(πs/2) - i (-1)^n sin(πs/2))`. -/
noncomputable def mainTerm (γ : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℂ :=
  ((γ n) ^ (-s) : ℝ) *
    ((Real.cos (Real.pi * s / 2) : ℂ) -
      (((-1 : ℝ) ^ n * Real.sin (Real.pi * s / 2) : ℝ) : ℂ) * Complex.I)

/-- Riemann-von Mangoldt ordinate growth hypothesis `γ n ≍ (n+2) / log(n+2)`
with nondecreasing positive ordinates. -/
def HasRvMGrowth (γ : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < γ n) ∧
  Monotone γ ∧
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ n : ℕ,
      c₁ * ((n + 2 : ℝ) / Real.log (n + 2)) ≤ γ n ∧
      γ n ≤ c₂ * ((n + 2 : ℝ) / Real.log (n + 2))

/-- Pairing identity, explicit `O_s(γ n ^ (-s - 1))` asymptotic bound, and the full
convergence/divergence dichotomy for `s > 1`, `s = 1`, and `0 < s < 1`. -/
theorem main :
    (∀ (β γ : ℕ → ℝ) (s : ℝ) (n : ℕ), 0 < γ n →
      (mu β γ n) ^ (-s : ℂ) + (starRingEnd ℂ (mu β γ n)) ^ (-s : ℂ) =
        (rho β γ n) ^ (-s : ℂ) + (starRingEnd ℂ (rho β γ n)) ^ (-s : ℂ) ∧
      ((mu β γ n) ^ (-s : ℂ)).re = ((rho β γ n) ^ (-s : ℂ)).re) ∧
    (∀ (β γ : ℕ → ℝ) (s : ℝ) (n : ℕ), 0 < γ n → 0 < s →
      ‖(mu β γ n) ^ (-s : ℂ) - mainTerm γ s n‖ ≤
        3 * s * |β n| * (γ n) ^ (-(s + 1))) ∧
    ∀ (β γ : ℕ → ℝ) (B : ℝ), (∀ n, |β n| ≤ B) → HasRvMGrowth γ →
      (∀ s : ℝ, 1 < s → Summable (fun n : ℕ => (mu β γ n) ^ (-s : ℂ))) ∧
      ((∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (mu β γ n) ^ (-1 : ℂ)) atTop (𝓝 L)) ∧
        ¬ Summable (fun n : ℕ => ‖(mu β γ n) ^ (-1 : ℂ)‖) ∧
        Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (rho β γ n) ^ (-1 : ℂ)).im) atTop atBot) ∧
      (∀ s : ℝ, 0 < s → s < 1 →
        Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (mu β γ n) ^ (-s : ℂ)).re) atTop atTop ∧
        (∃ L : ℝ, Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, (mu β γ n) ^ (-s : ℂ)).im) atTop (𝓝 L)) ∧
        (∃ L : ℂ, Tendsto (fun N : ℕ =>
          ∑ n ∈ Finset.range N,
            ((mu β γ n) ^ (-s : ℂ) - (starRingEnd ℂ (mu β γ n)) ^ (-s : ℂ))) atTop (𝓝 L))) := by
  sorry

end OMA.S_mo_126184
