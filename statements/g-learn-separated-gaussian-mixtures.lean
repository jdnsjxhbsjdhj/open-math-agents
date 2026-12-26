import Mathlib

namespace OMA.S_g_learn_separated_gaussian_mixtures

/-- Exact centered second-moment (covariance) bilinear form of a balanced mixture of two
spherical Gaussians `(1/2) N(μ₁, σ² I_d) + (1/2) N(μ₂, σ² I_d)` in `ℝ^d`. -/
noncomputable def mixCov2 {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (σsq : ℝ)
    (u w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  σsq * inner ℝ u w + (1 / 4 : ℝ) * inner ℝ (μ₁ - μ₂) u * inner ℝ (μ₁ - μ₂) w

/-- Density of an isotropic spherical Gaussian `N(μ, σ² I_d)` in `ℝ^d`. -/
noncomputable def gaussDensity {d : ℕ} (σ : ℝ) (μ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (- ‖x - μ‖ ^ 2 / (2 * σ ^ 2))

/-- Pairwise distance-threshold cluster around sample `a` at radius `2 * R`. -/
noncomputable def thresholdCluster {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (a : Fin N) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun b => ‖x a - x b‖ < 2 * R) (Classical.decPred _) Finset.univ

/-- Three foundational structural theorems for learning well-separated spherical Gaussian mixtures
in `ℝ^d`:
(1) Exact spectral identifiability and closed-form recovery of both means `{μ₁, μ₂}` and unknown
    variance `σ²` from the first two moments of any balanced 2-component spherical Gaussian mixture
    in dimension `d ≥ 2`;
(2) Exact `O(N² d)` pairwise distance-threshold clustering and empirical mean recovery for
    `k`-component mixtures separated by `Δ ≥ 4 R` under noise radius `R`;
(3) Dimension-free exact maximum-likelihood (Voronoi) classification of any sample `x = μ_i + z`
    whose `k - 1` directional projections onto `(μ_j - μ_i) / ‖μ_j - μ_i‖` are `< Δ / 2`. -/
theorem main :
    (∀ (d : ℕ) (_hd : 2 ≤ d) (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (_hne : μ₁ ≠ μ₂) (σsq : ℝ),
      (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        σsq ≤ mixCov2 μ₁ μ₂ σsq u u ∧
        mixCov2 μ₁ μ₂ σsq u u ≤ σsq + (1 / 4 : ℝ) * ‖μ₁ - μ₂‖ ^ 2) ∧
      (∃ u₀ : EuclideanSpace ℝ (Fin d), ‖u₀‖ = 1 ∧ mixCov2 μ₁ μ₂ σsq u₀ u₀ = σsq) ∧
      (∃ u₁ : EuclideanSpace ℝ (Fin d), ‖u₁‖ = 1 ∧
        mixCov2 μ₁ μ₂ σsq u₁ u₁ = σsq + (1 / 4 : ℝ) * ‖μ₁ - μ₂‖ ^ 2) ∧
      (∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
        mixCov2 μ₁ μ₂ σsq u u = σsq + (1 / 4 : ℝ) * ‖μ₁ - μ₂‖ ^ 2 →
        let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • (μ₁ + μ₂)
        let r : ℝ := Real.sqrt (mixCov2 μ₁ μ₂ σsq u u - σsq)
        ({m + r • u, m - r • u} : Set (EuclideanSpace ℝ (Fin d))) = {μ₁, μ₂})) ∧
    (∀ (d k N : ℕ) (Δ R : ℝ) (μ : Fin k → EuclideanSpace ℝ (Fin d))
      (label : Fin N → Fin k) (z : Fin N → EuclideanSpace ℝ (Fin d)),
      (∀ i j : Fin k, i ≠ j → Δ ≤ ‖μ i - μ j‖) →
      (∀ m : Fin N, ‖z m‖ < R) →
      4 * R ≤ Δ →
      let x : Fin N → EuclideanSpace ℝ (Fin d) := fun m => μ (label m) + z m
      (∀ a b : Fin N, ‖x a - x b‖ < 2 * R ↔ label a = label b) ∧
      (∀ a : Fin N,
        thresholdCluster x R a = Finset.univ.filter (fun b => label b = label a) ∧
        ‖(((thresholdCluster x R a).card : ℝ)⁻¹ • ∑ b ∈ thresholdCluster x R a, x b) -
          μ (label a)‖ < R)) ∧
    (∀ (d k : ℕ) (σ Δ : ℝ) (μ : Fin k → EuclideanSpace ℝ (Fin d))
      (i : Fin k) (z : EuclideanSpace ℝ (Fin d)),
      0 < σ → 0 < Δ →
      (∀ j : Fin k, j ≠ i → Δ ≤ ‖μ j - μ i‖) →
      (∀ j : Fin k, j ≠ i → inner ℝ z (‖μ j - μ i‖⁻¹ • (μ j - μ i)) < Δ / 2) →
      ∀ j : Fin k, j ≠ i → gaussDensity σ (μ j) (μ i + z) < gaussDensity σ (μ i) (μ i + z)) := by
  sorry

end OMA.S_g_learn_separated_gaussian_mixtures
