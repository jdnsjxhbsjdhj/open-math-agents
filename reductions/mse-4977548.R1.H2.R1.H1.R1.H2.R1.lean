import OMAReductions.R_mse_4977548_R1_H2_R1_H1_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H1.R1.H2.R1 of step mse-4977548.R1.H2.R1.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
# Range split of the even case

The step asks, for each `k ≥ 151` with `k + 1` not prime, for odd primes `r, s, p` with
`r s = 2 k + p`.

* `H1`: the step for `151 ≤ k ≤ 10000`. A finite computation (witnesses `r ≤ 19`, `p ≤ 823`).
* `H2`: the step for `10000 < k ≤ 100000`. A finite computation (witnesses `r ≤ 19`, `p ≤ 541`).
* `H3`: the step for `k > 100000`. This is the open part (a Goldbach-type problem).

Numerical check: the conclusion holds for all `k` with `100000 < k ≤ 400000`
(witnesses `r ≤ 19`, `p ≤ 1051`).
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1

/-- The finite range `151 ≤ k ≤ 10000`. -/
def H1 : Prop := ∀ k : ℕ, 151 ≤ k → k ≤ 10000 → ¬ (k + 1).Prime →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ Odd r ∧ Odd s ∧ Odd p ∧ r * s = 2 * k + p

/-- The finite range `10000 < k ≤ 100000`. -/
def H2 : Prop := ∀ k : ℕ, 10000 < k → k ≤ 100000 → ¬ (k + 1).Prime →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ Odd r ∧ Odd s ∧ Odd p ∧ r * s = 2 * k + p

/-- The open part: `k > 100000`. -/
def H3 : Prop := ∀ k : ℕ, 100000 < k → ¬ (k + 1).Prime →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ Odd r ∧ Odd s ∧ Odd p ∧ r * s = 2 * k + p

theorem main : H1 → H2 → H3 → OMA.R_mse_4977548_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 k hk hq
  by_cases ha : k ≤ 10000
  · exact h1 k hk ha hq
  · by_cases hb : k ≤ 100000
    · exact h2 k (by omega) hb hq
    · exact h3 k (by omega) hq

end OMA.R_mse_4977548_R1_H2_R1_H1_R1_H2_R1
