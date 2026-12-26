import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step mse-4977548.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Range split of the residue class `m = 6 k + 1`, above `k = 3589007`

The step asks, for each `k > 3589007` with `6 k + 5` and `6 k + 7` not prime, for a prime
`q` with `q % 6 = 5` and `2 q + 6 k + 1` prime.

* `H1`: the step for `3589007 < k ≤ 9880463` (that is, `k < 3589008 + 48 * 2 ^ 17`). A finite
  computation: windowed bitmask sieves, 48 chunks of `2 ^ 17` values of `k`, each covered by
  at most 47 primes `q ≤ 1031` with `q % 6 = 5`.
* `H2`: the step for `k > 9880463`. This is the open part (a Lemoine-type problem: it needs
  primes `q` and `2 q + 6 k + 1` together).

`lossless` proves that the parent step implies `H1 ∧ H2`. Numerical check: `H2` holds for
all `9880463 < k ≤ 10880463` with witnesses `q ≤ 743`.
-/

namespace OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The finite range `3589007 < k ≤ 9880463`. -/
def H1 : Prop := ∀ k : ℕ, 3589007 < k → k ≤ 9880463 → ¬ (6 * k + 5).Prime →
  ¬ (6 * k + 7).Prime → ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime

/-- The open part: `k > 9880463`. -/
def H2 : Prop := ∀ k : ℕ, 9880463 < k → ¬ (6 * k + 5).Prime → ¬ (6 * k + 7).Prime →
  ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime

theorem main : H1 → H2 → OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk h5 h7
  by_cases h : k ≤ 9880463
  · exact h1 k hk h h5 h7
  · exact h2 k (by omega) h5 h7

/-- The parent step implies both hypotheses. -/
theorem lossless (h : OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 :=
  ⟨fun k hk _ h5 h7 => h k hk h5 h7, fun k hk h5 h7 => h k (by omega) h5 h7⟩

end OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
