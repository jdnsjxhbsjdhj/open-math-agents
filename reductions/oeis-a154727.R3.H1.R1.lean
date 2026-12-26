import OMAReductions.R_oeis_a154727_R3

/-!
Split H1 interval 8 ≤ n at n = 308.
-/

namespace OMA.R_oeis_a154727_R3_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 308 → (n : ℝ) / (2 * Real.log n) <
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
        ∑ d ∈ (2 * n - p).divisors,
          (μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → (n : ℝ) / (2 * Real.log n) <
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ Squarefree (2 * n - p)),
        ∑ d ∈ (2 * n - p).divisors,
          (μ d : ℝ) * max (2 * Real.log n / 5 - Real.log d) 0

theorem main : H1 → H2 → OMA.R_oeis_a154727_R3.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 308
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a154727_R3_H1_R1
