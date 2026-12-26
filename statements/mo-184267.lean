import Mathlib

/-!
# Euler-Maruyama for geometric Brownian motion: exact mean-square error

Source: https://mathoverflow.net/questions/184267

The post asks about the state of the art of numerical methods for stochastic differential
equations driven by rough noise, and about chaos based methods. The benchmark on which strong
convergence rates are calibrated is the linear multiplicative equation dX = sigma X dW,
X(0) = 1, with exact solution X(T) = exp(sigma W(T) - sigma^2 T / 2).

Model. N independent Brownian increments with variance v (time step v, final time T = N v) are
the coordinates of omega in Fin N -> R under the product of N centred Gaussian laws of variance
v. The Euler-Maruyama approximation is the product of the factors 1 + sigma omega_i, and the exact
solution at time T is exp(sigma (omega_1 + ... + omega_N) - sigma^2 T / 2), on the same paths.

theorem main proves
1. the exact mean-square error: E (X_N - X(T))^2 = exp(sigma^2 T) - (1 + sigma^2 v)^N;
2. the strong rate: E (X_N - X(T))^2 is at most N (sigma^2 v)^2 exp(sigma^2 T), which is
   (sigma^2 T)^2 exp(sigma^2 T) / N, so the root mean-square error is O(N^(-1/2)) (strong order
   one half).
-/

namespace OMA.S_mo_184267

open MeasureTheory ProbabilityTheory

/-- The Euler-Maruyama approximation of dX = sigma X dW, X(0) = 1, along the increments omega. -/
noncomputable def eulerM (σ : ℝ) (N : ℕ) (ω : Fin N → ℝ) : ℝ :=
  ∏ i, (1 + σ * ω i)

/-- The exact solution of dX = sigma X dW, X(0) = 1, at time N v along the same path. -/
noncomputable def exactGBM (σ : ℝ) (v : NNReal) (N : ℕ) (ω : Fin N → ℝ) : ℝ :=
  Real.exp (σ * ∑ i, ω i - σ ^ 2 * (N * (v : ℝ)) / 2)

theorem main : ∀ (σ : ℝ) (N : ℕ) (v : NNReal),
    (∫ ω, (eulerM σ N ω - exactGBM σ v N ω) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 v)) =
      Real.exp (σ ^ 2 * (N * (v : ℝ))) - (1 + σ ^ 2 * (v : ℝ)) ^ N ∧
    (∫ ω, (eulerM σ N ω - exactGBM σ v N ω) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 v)) ≤
      N * (σ ^ 2 * (v : ℝ)) ^ 2 * Real.exp (σ ^ 2 * (N * (v : ℝ))) := by
  sorry

end OMA.S_mo_184267
