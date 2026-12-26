import Mathlib

/-!
# Maximum number of modes of a three-component bivariate Gaussian mixture

Source: https://arxiv.org/abs/2608.01776
Credit: @IamSteveV
-/

namespace OMA.S_three_component_bivariate_gaussian_mixture_modes

/-- The bivariate Gaussian density with mean `μ` and (positive definite) covariance `Cov`. -/
noncomputable def gaussianDensity (μ : EuclideanSpace ℝ (Fin 2)) (Cov : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let x' := WithLp.equiv 2 (Fin 2 → ℝ) x
  let μ' := WithLp.equiv 2 (Fin 2 → ℝ) μ
  (2 * Real.pi)⁻¹ * Cov.det ^ (-(1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * ((x' - μ') ⬝ᵥ Cov⁻¹.mulVec (x' - μ')))

/-- The density of a three-component Gaussian mixture with weights `w`, means `μ` and
covariances `Cov`. -/
noncomputable def mixtureDensity (w : Fin 3 → ℝ) (μ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (Cov : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i, w i * gaussianDensity (μ i) (Cov i) x

/-- Is `8` a lower bound for `M`, the maximum number of modes (local maxima) of a mixture of
three Gaussian densities on `ℝ²`, allowing distinct covariances? I.e. does there exist such a
mixture with at least `8` modes? -/
theorem main : ∃ (w : Fin 3 → ℝ) (μ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (Cov : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ),
    (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, (Cov i).PosDef) ∧
      8 ≤ {x : EuclideanSpace ℝ (Fin 2) | IsLocalMax (mixtureDensity w μ Cov) x}.ncard := by
  sorry

end OMA.S_three_component_bivariate_gaussian_mixture_modes
