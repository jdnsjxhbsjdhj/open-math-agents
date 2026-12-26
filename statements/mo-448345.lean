import Mathlib

/-!
Source: https://mathoverflow.net/questions/448345
Credit: @Kay0k1

Misner space as a model answering whether timelike incompleteness in a stably causal spacetime
can come from a Cauchy horizon with no curvature singularity. We work in null coordinates
(u, v) of flat two dimensional Minkowski space with metric -4 du dv. A tangent vector (a, b) is
future causal when a, b are nonnegative and not both zero. The Misner region is u, v > 0 modulo
the boost (u, v) to (exp(pi) u, exp(-pi) v); in Misner coordinates u = exp(psi/2),
v = T exp(-psi/2) the metric is T dpsi^2 - 2 dT dpsi with psi of period 2 pi and T = u v.
-/

namespace OMA.S_mo_448345

/-- Lorentzian square norm of the tangent vector (a, b) for the flat metric -4 du dv. -/
def lnorm (a b : ℝ) : ℝ := -4 * a * b

/-- Future directed causal tangent vector in null coordinates. -/
def FutureCausal (a b : ℝ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0)

/-- The n-th power of the boost generating the Misner identification. -/
noncomputable def boost (n : ℤ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp (n * Real.pi) * p.1, Real.exp (-(n * Real.pi)) * p.2)

theorem main :
    (∀ T ψ dT dψ : ℝ,
      lnorm (Real.exp (ψ / 2) / 2 * dψ)
          (Real.exp (-(ψ / 2)) * dT - T * Real.exp (-(ψ / 2)) / 2 * dψ) =
        T * dψ ^ 2 - 2 * dT * dψ ∧
      Real.exp (ψ / 2) * (T * Real.exp (-(ψ / 2))) = T) ∧
    (∀ (n : ℤ) (p : ℝ × ℝ) (a b : ℝ),
      lnorm (Real.exp (n * Real.pi) * a) (Real.exp (-(n * Real.pi)) * b) = lnorm a b ∧
      (FutureCausal a b → FutureCausal (Real.exp (n * Real.pi) * a)
        (Real.exp (-(n * Real.pi)) * b)) ∧
      (boost n p).1 * (boost n p).2 = p.1 * p.2 ∧
      (0 < p.1 → 0 < (boost n p).1) ∧ (0 < p.2 → 0 < (boost n p).2)) ∧
    (∀ u v u' v' : ℝ → ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u' s) s ∧ HasDerivAt v (v' s) s ∧
        FutureCausal (u' s) (v' s) ∧ 0 < u s ∧ 0 < v s) →
      StrictMonoOn (fun s => u s * v s) (Set.Icc 0 1) ∧
      ∀ n : ℤ, (u 1, v 1) ≠ boost n (u 0, v 0)) ∧
    (∀ u0 v0 a b : ℝ, 0 < u0 → 0 < v0 → FutureCausal a b →
      ∃ s0 : ℝ, 0 < s0 ∧ (∀ s, 0 ≤ s → s < s0 → 0 < u0 - a * s ∧ 0 < v0 - b * s) ∧
        (u0 - a * s0) * (v0 - b * s0) = 0) ∧
    (∀ u0 v0 a b : ℝ, 0 < u0 → 0 < v0 → 0 ≤ a → a * v0 < b * u0 →
      0 < v0 / b ∧ 0 < u0 - a * (v0 / b) ∧ v0 - b * (v0 / b) = 0 ∧
      ∀ s, 0 ≤ s → s < v0 / b → 0 < u0 - a * s ∧ 0 < v0 - b * s) ∧
    (∀ T : ℝ, T ≤ 0 → ∀ ψ : ℝ,
      HasDerivAt (fun r => Real.exp (r / 2)) (Real.exp (ψ / 2) / 2) ψ ∧
      HasDerivAt (fun r => T * Real.exp (-(r / 2))) (-(T * Real.exp (-(ψ / 2))) / 2) ψ ∧
      lnorm (Real.exp (ψ / 2) / 2) (-(T * Real.exp (-(ψ / 2))) / 2) = T ∧
      0 < Real.exp (ψ / 2) ∧
      boost 1 (Real.exp (ψ / 2), T * Real.exp (-(ψ / 2))) =
        (Real.exp ((ψ + 2 * Real.pi) / 2), T * Real.exp (-((ψ + 2 * Real.pi) / 2)))) := by
  sorry

end OMA.S_mo_448345
