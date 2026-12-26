import Mathlib

/-!
# Zeros of the inverse dilogarithm

Source: https://mathoverflow.net/questions/432251
Credit: @MMexicann

Dror Speiser specifies the power-series interpretation in the comments.
We take the compositional inverse at zero and ask for its complex zeros
throughout its open disk of convergence. Equivalently, test every open
disk centered at zero on which that germ is analytic. The inverse identity
is only assumed near zero. This does not concern other branches reached
by multivalued continuation of the dilogarithm along arbitrary paths.
-/

open Filter Metric
open scoped Topology

namespace OMA.S_mo_432251

noncomputable def li₂ (z : ℂ) : ℂ := ∑' n : ℕ, z^(n+1) / ((n:ℂ)+1)^2

def InverseOn (f : ℂ → ℂ) (R : ℝ) : Prop :=
  AnalyticOnNhd ℂ f (ball 0 R) ∧ f 0 = 0 ∧ ∀ᶠ z in 𝓝 0, li₂ (f z) = z

theorem main : (∃ (f : ℂ → ℂ) (R : ℝ), 0 < R ∧ InverseOn f R) ∧
    ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → InverseOn f R →
    ∀ z ∈ ball (0:ℂ) R, f z = 0 ↔ z = 0 := by
  sorry

end OMA.S_mo_432251
