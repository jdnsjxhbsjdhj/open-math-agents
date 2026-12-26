import Mathlib

/-!
# Harmonic maps versus Teichmüller maps between Riemann surfaces

Source: https://mathoverflow.net/questions/375731

Given a marked Riemann surface `(X, φ)` in Teichmüller space and a nonzero holomorphic quadratic
differential `q` on `X`, the Teichmüller ray `Y_t = exp(tq)` stretches along `q` at unit speed in
the Teichmüller metric (`d(X, Y_t) = t`). On the other hand, by Wolf's parametrization, the
quadratic differential `tq` determines a unique marked Riemann surface `Y'_t` and harmonic
diffeomorphism `u_t : X → Y'_t` with Hopf differential `tq`. The question asks how `Y_t` and
`Y'_t` are related and how the distance between them behaves.

## Reading taken

We formalize the analytic core that derives the two-sided distance estimate and asymptotic
separation speed from the polar Bochner equations and the marked-distance comparison (taking the
geometric PDE inputs as assumptions):

* `PolarBochnerDatum` packages a pseudo-metric space `(T, dist)` (modelling Teichmüller space)
  with basepoint `X`, a unit-speed Teichmüller ray `Y`, a harmonic-map ray `Y'`, holomorphic and
  antiholomorphic energy densities `H, L : ℝ → ℝ` at a regular point where `|q|/σ = c₀ > 0`
  satisfying the Hopf-differential relation `H t * L t = (c₀ * t)^2` and the two-sided Jacobian
  bound `0 < j₁ ≤ H t - L t ≤ j₂` coming from the Bochner maximum principle, and additive
  comparison constants `A₁, A₂` relating `dist X (Y' t)` to the pointwise half-logarithmic
  dilatation `halfLogDilatation (H t) (L t)`.
* `main` proves that for every such datum:
  1. `halfLogDilatation (H t) (L t) = (1/2) * arsinh (2 * c₀ * t / (H t - L t))` exactly.
  2. `dist X (Y' t)` lies between `(1/2) * arsinh (2 * c₀ * t / j₂) - A₁` and
     `(1/2) * arsinh (2 * c₀ * t / j₁) + A₂` for all `t ≥ 0`.
  3. `dist (Y t) (Y' t)` lies between `t - (1/2) * arsinh (2 * c₀ * t / j₁) - A₂` and
     `t + (1/2) * arsinh (2 * c₀ * t / j₁) + A₂` for all `t ≥ 0`.
  4. `dist X (Y' t) / log t → 1/2` as `t → ∞`.
  5. `dist (Y t) (Y' t) / t → 1` as `t → ∞`.

The model datum `T = ℝ`, `X = 0`, `Y t = t`, `c₀ = 1`, `j₁ = j₂ = 1`,
`H t = (1 + √(1 + 4 t²)) / 2`, `L t = (√(1 + 4 t²) - 1) / 2`, `Y' t = (1/2) * arsinh (2 t)`,
`A₁ = A₂ = 0` shows that `PolarBochnerDatum` is nonempty.

## What is not covered

The existence and uniqueness of harmonic diffeomorphisms between hyperbolic surfaces, the
derivation of the polar Bochner PDE `Δ_σ log H = 2(H - L - 1)` and its maximum-principle bounds,
and the derivation of the marked-distance comparison with the pointwise dilatation are assumed in
`PolarBochnerDatum` rather than proved from a formalization of Riemann surfaces and Teichmüller
space.
-/

namespace OMA.S_mo_375731

open Filter Topology

/-- Pointwise half-logarithmic dilatation `(1/2) log K` of a harmonic map with holomorphic and
antiholomorphic energy densities `H` and `L`. -/
noncomputable def halfLogDilatation (H L : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((Real.sqrt H + Real.sqrt L) / (Real.sqrt H - Real.sqrt L))

/-- Analytic datum extracting the polar Bochner relations and marked-distance comparison for a
Teichmüller ray `Y` and a harmonic-map ray `Y'` starting at `X`. -/
structure PolarBochnerDatum (T : Type) [PseudoMetricSpace T] where
  X : T
  Y : ℝ → T
  Y' : ℝ → T
  H : ℝ → ℝ
  L : ℝ → ℝ
  c₀ : ℝ
  j₁ : ℝ
  j₂ : ℝ
  A₁ : ℝ
  A₂ : ℝ
  hc₀ : 0 < c₀
  hj₁ : 0 < j₁
  hj₁₂ : j₁ ≤ j₂
  hY_zero : Y 0 = X
  hY'_zero : Y' 0 = X
  hY_dist : ∀ t : ℝ, 0 ≤ t → dist X (Y t) = t
  hL_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ L t
  hH_gt_L : ∀ t : ℝ, 0 ≤ t → L t < H t
  hHL : ∀ t : ℝ, 0 ≤ t → H t * L t = (c₀ * t) ^ 2
  hJ_lo : ∀ t : ℝ, 0 ≤ t → j₁ ≤ H t - L t
  hJ_hi : ∀ t : ℝ, 0 ≤ t → H t - L t ≤ j₂
  hdist_lo : ∀ t : ℝ, 0 ≤ t → halfLogDilatation (H t) (L t) - A₁ ≤ dist X (Y' t)
  hdist_hi : ∀ t : ℝ, 0 ≤ t → dist X (Y' t) ≤ halfLogDilatation (H t) (L t) + A₂

theorem main :
    ∀ {T : Type} [PseudoMetricSpace T] (D : PolarBochnerDatum T),
      (∀ t : ℝ, 0 ≤ t →
        halfLogDilatation (D.H t) (D.L t) =
          (1 / 2 : ℝ) * Real.arsinh (2 * (D.c₀ * t) / (D.H t - D.L t))) ∧
      (∀ t : ℝ, 0 ≤ t →
        (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₂) - D.A₁ ≤ dist D.X (D.Y' t) ∧
        dist D.X (D.Y' t) ≤ (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) + D.A₂) ∧
      (∀ t : ℝ, 0 ≤ t →
        t - (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) - D.A₂ ≤ dist (D.Y t) (D.Y' t) ∧
        dist (D.Y t) (D.Y' t) ≤ t + (1 / 2 : ℝ) * Real.arsinh (2 * D.c₀ * t / D.j₁) + D.A₂) ∧
      Tendsto (fun t : ℝ => dist D.X (D.Y' t) / Real.log t) atTop (𝓝 (1 / 2 : ℝ)) ∧
      Tendsto (fun t : ℝ => dist (D.Y t) (D.Y' t) / t) atTop (𝓝 (1 : ℝ)) := by
  sorry

end OMA.S_mo_375731
