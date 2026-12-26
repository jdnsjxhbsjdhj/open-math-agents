import OMAReductions.R_oeis_a210245_R1

namespace OMA.R_oeis_a210245_R1_H2_R1

/-- Discharges all inhomogeneous indices `j < 0` or `q ≤ 2 * j` via `0 < 2 * arctan(π / log 2) / π < 1`, which gives `|q * A - (2 * j + 1)| ≥ 1 ≥ 3 * (3 / 8)^q`. -/
def H1 : Prop :=
  ∀ q : ℕ, 10 ^ 1000 + 1 < q → ∀ j : ℤ, (j < 0 ∨ (q : ℤ) ≤ 2 * j) →
    3 * (3 / 8 : ℝ) ^ q ≤
      |(q : ℝ) * (2 * Real.arctan (Real.pi / Real.log 2) / Real.pi) - (2 * (j : ℝ) + 1)|

/-- Remaining bounded inhomogeneous indices `0 ≤ j` with `2 * j < q` for `10^1000 + 1 < q`. -/
def H2 : Prop :=
  ∀ q : ℕ, 10 ^ 1000 + 1 < q → ∀ j : ℤ, 0 ≤ j → 2 * j < (q : ℤ) →
    3 * (3 / 8 : ℝ) ^ q ≤
      |(q : ℝ) * (2 * Real.arctan (Real.pi / Real.log 2) / Real.pi) - (2 * (j : ℝ) + 1)|

theorem main : H1 → H2 → OMA.R_oeis_a210245_R1.H2 := by
  intro h1 h2 q hq j
  by_cases hj0 : j < 0
  · exact h1 q hq j (Or.inl hj0)
  · by_cases hjq : (q : ℤ) ≤ 2 * j
    · exact h1 q hq j (Or.inr hjq)
    · exact h2 q hq j (by omega) (by omega)

end OMA.R_oeis_a210245_R1_H2_R1
