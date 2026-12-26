import OMAReductions.R_oeis_a004081_R1
import Mathlib

namespace OMA.R_oeis_a004081_R1_H2_R1

open OMA.S_oeis_a004081

/-- For any real target `x` and `n ≥ 1`, every integer `j` other than the nearest integer
    `⌊x + 1/2⌋` satisfies `|(n : ℝ)^2 * (x - j)| ≥ 1/2 > 1/8`. -/
def H1 : Prop :=
  ∀ (x : ℝ) (n : ℕ) (j : ℤ), 1 ≤ n → j ≠ Int.floor (x + 1 / 2) →
    (1 / 8 : ℝ) < |(n : ℝ) ^ 2 * (x - (j : ℝ))|

/-- Single-candidate inhomogeneous approximation bound at the nearest integer `⌊x + 1/2⌋`. -/
def H2 : Prop :=
  let c := Real.exp eulerGamma
  ∀ n : ℕ, 1 ≤ n →
    let x : ℝ := (n : ℝ) / (2 - c) - 1 / 2 + c / (24 * (n : ℝ))
    (1 / 8 : ℝ) < |(n : ℝ) ^ 2 * (x - (Int.floor (x + 1 / 2) : ℝ))|

theorem main : H1 → H2 → OMA.R_oeis_a004081_R1.H2 := by
  intro h1 h2 n hn j
  let c := Real.exp eulerGamma
  let x : ℝ := (n : ℝ) / (2 - c) - 1 / 2 + c / (24 * (n : ℝ))
  by_cases hj : j = Int.floor (x + 1 / 2)
  · subst hj
    exact h2 n hn
  · exact h1 x n j hn hj

end OMA.R_oeis_a004081_R1_H2_R1
