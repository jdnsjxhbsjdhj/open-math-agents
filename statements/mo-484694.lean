import Mathlib

/-!
Source: https://mathoverflow.net/questions/484694
Credit: @Kay0k1

Rank-one semilinear model over a valued field. An isometric Frobenius makes the norm of the multiplier basis independent. A two-sided bounded orbit of a nonzero vector forces unit norm, and unit norm makes every forward orbit constant in norm. This does not construct either stack or identify analytic representations.
-/

namespace OMA.S_mo_484694

def step {K : Type} [NormedField K] (σ : K →+* K) (a x : K) := a * σ x

theorem main :
  ∀ (K : Type) [NormedField K] (σ : K →+* K) (a : K),
    (∀ x, ‖σ x‖ = ‖x‖) →
    (∀ b : K, b ≠ 0 → ‖step σ a b / b‖ = ‖a‖) ∧
    (‖a‖ = 1 ↔ ∃ x : K, x ≠ 0 ∧ ∃ c C : ℝ, 0 < c ∧
      ∀ n : ℕ, c ≤ ‖(step σ a)^[n] x‖ ∧ ‖(step σ a)^[n] x‖ ≤ C) := by
  sorry

end OMA.S_mo_484694
