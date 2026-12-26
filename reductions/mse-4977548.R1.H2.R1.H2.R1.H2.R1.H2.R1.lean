import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mse-4977548.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Range split of the residue class `m = 6 k + 1`

The step asks, for each `k ≥ 50000` with `6 k + 5` and `6 k + 7` not prime, for a prime
`q` with `q % 6 = 5` and `2 q + 6 k + 1` prime.

* `H1`: the step for `50000 ≤ k ≤ 312143` (that is, `k < 50000 + 2 ^ 18`). A finite
  computation: 40 primes `q ≤ 401` with `q % 6 = 5` cover the range.
* `H2`: the step for `k > 312143`. This is the open part (a Goldbach-type problem: it needs
  primes `q` and `2 q + 6 k + 1` together).

`lossless` proves that the parent step implies `H1 ∧ H2`. Numerical check: the parent
notes record the conclusion for all `m < 20000000`.
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The finite range `50000 ≤ k ≤ 312143`. -/
def H1 : Prop := ∀ k : ℕ, 50000 ≤ k → k ≤ 312143 → ¬ (6 * k + 5).Prime →
  ¬ (6 * k + 7).Prime → ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime

/-- The open part: `k > 312143`. -/
def H2 : Prop := ∀ k : ℕ, 312143 < k → ¬ (6 * k + 5).Prime → ¬ (6 * k + 7).Prime →
  ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime

theorem main : H1 → H2 → OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk h5 h7
  by_cases h : k ≤ 312143
  · exact h1 k hk h h5 h7
  · exact h2 k (by omega) h5 h7

/-- The parent step implies both hypotheses. -/
theorem lossless (h : OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 :=
  ⟨fun k hk _ h5 h7 => h k hk h5 h7, fun k hk h5 h7 => h k (by omega) h5 h7⟩

end OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1
