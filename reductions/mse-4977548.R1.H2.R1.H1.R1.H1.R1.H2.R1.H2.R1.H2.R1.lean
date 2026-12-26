import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step mse-4977548.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Range split of the open odd case `k > 80000`

The step asks, for each `k > 80000` with `2 k + 3` not a product of two primes, for primes
`s, p` with `2 s = 2 k + 1 + p`.

* `H1`: the step for `80000 < k ≤ 120000`. A finite computation (witnesses `p` prime, `p > 348`).
* `H2`: the step for `k > 120000`. This is the open part (a Goldbach-type problem).

Numerical check: the conclusion holds for all `k` with `120000 < k < 2000000`.
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- The finite range `80000 < k ≤ 120000`. -/
def H1 : Prop := ∀ k : ℕ, 80000 < k → k ≤ 120000 →
    (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r * s = 2 * k + 3) →
    ∃ s p : ℕ, s.Prime ∧ p.Prime ∧ 2 * s = 2 * k + 1 + p

/-- The open part: `k > 120000`. -/
def H2 : Prop := ∀ k : ℕ, 120000 < k →
    (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r * s = 2 * k + 3) →
    ∃ s p : ℕ, s.Prime ∧ p.Prime ∧ 2 * s = 2 * k + 1 + p

theorem main : H1 → H2 → OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk hq
  by_cases h : k ≤ 120000
  · exact h1 k hk h hq
  · exact h2 k (by omega) hq

end OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
