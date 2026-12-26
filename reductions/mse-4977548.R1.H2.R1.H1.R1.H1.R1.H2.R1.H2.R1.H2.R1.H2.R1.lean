import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mse-4977548.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Range split of the open odd case `k > 120000`

The step asks, for each `k > 120000` with `2 k + 3` not a product of two primes, for primes
`s, p` with `2 s = 2 k + 1 + p`.

* `H1`: the step for `120000 < k ≤ 400000`. A finite computation (witnesses `p` prime, `p > 640`).
* `H2`: the step for `k > 400000`. This is the open part (a Goldbach-type problem: it needs
  primes `p` and `(2 k + 1 + p) / 2` together).

Numerical check: the conclusion holds for all `k` with `400000 < k ≤ 200000000`
(least `p` at most `3271`).
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The finite range `120000 < k ≤ 400000`. -/
def H1 : Prop := ∀ k : ℕ, 120000 < k → k ≤ 400000 →
    (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r * s = 2 * k + 3) →
    ∃ s p : ℕ, s.Prime ∧ p.Prime ∧ 2 * s = 2 * k + 1 + p

/-- The open part: `k > 400000`. -/
def H2 : Prop := ∀ k : ℕ, 400000 < k →
    (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r * s = 2 * k + 3) →
    ∃ s p : ℕ, s.Prime ∧ p.Prime ∧ 2 * s = 2 * k + 1 + p

theorem main : H1 → H2 → OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk hq
  by_cases h : k ≤ 400000
  · exact h1 k hk h hq
  · exact h2 k (by omega) hq

end OMA.R_mse_4977548_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
