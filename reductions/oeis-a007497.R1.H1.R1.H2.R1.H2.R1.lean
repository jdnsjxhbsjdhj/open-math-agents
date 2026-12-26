import OMAReductions.R_oeis_a007497_R1_H1_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a007497_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a007497

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 55 < n → 0 < k → a (n - 1) = 2 * k ^ 2 →
    (1 / 2 : ℝ) * Real.log n <
      ∏ p ∈ (ArithmeticFunction.sigma 1 (2 * k ^ 2)).primeFactors, (1 + (p : ℝ)⁻¹)

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 55 < n → 0 < k → a (n - 1) = 2 * k ^ 2 →
    (1 / 2 : ℝ) * Real.log n <
      ∏ p ∈ (ArithmeticFunction.sigma 1 (2 * k ^ 2)).primeFactors, (1 + (p : ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a007497_R1_H1_R1_H2_R1_H2_R1
