import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H1.R1.H2.R1.H3.R1 of step mse-4977548.R1.H2.R1.H1.R1.H2.R1.H3
-- Credit: @bigdegenenergy

/-!
# Range split of the open even case `k > 100000`

The step asks, for each `k > 100000` with `k + 1` not prime, for odd primes `r, s, p` with
`r s = 2 k + p`.

* `H1`: the step for `100000 < k ≤ 300000`. A finite computation (witnesses `r ≤ 19`,
  `450 < p ≤ 967`).
* `H2`: the step for `k > 300000`. This is the open part (a Goldbach-type problem).

Numerical check: the conclusion holds for all `k` with `300000 < k ≤ 1000000`
(witnesses `r ≤ 19`, `p ≤ 1153`).
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H3_R1

/-- The finite range `100000 < k ≤ 300000`. -/
def H1 : Prop := ∀ k : ℕ, 100000 < k → k ≤ 300000 → ¬ (k + 1).Prime →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ Odd r ∧ Odd s ∧ Odd p ∧ r * s = 2 * k + p

/-- The open part: `k > 300000`. -/
def H2 : Prop := ∀ k : ℕ, 300000 < k → ¬ (k + 1).Prime →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ Odd r ∧ Odd s ∧ Odd p ∧ r * s = 2 * k + p

theorem main : H1 → H2 → OMA.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 k hk hq
  by_cases h : k ≤ 300000
  · exact h1 k hk h hq
  · exact h2 k (by omega) hq

end OMA.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1_H3_R1
