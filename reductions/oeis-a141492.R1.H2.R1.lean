import OMAReductions.R_oeis_a141492_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a141492_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 1 ≤ n → ∀ k : ℤ,
    0 < ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10 →
    Real.log 10 / 6 * ((n : ℝ) / (10 : ℝ) ^ n) ^ 2 ≤
      ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 1 ≤ n → ∀ k : ℤ,
    0 < ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10 →
    Real.log 10 / 6 * ((n : ℝ) / (10 : ℝ) ^ n) ^ 2 ≤
      ((n : ℝ) / (10 : ℝ) ^ n) * (2 * (k : ℝ) + 1) - 2 / Real.log 10

theorem main : H1 → H2 → OMA.R_oeis_a141492_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a141492_R1_H2_R1
