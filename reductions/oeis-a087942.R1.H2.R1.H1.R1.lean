import OMAReductions.R_oeis_a087942_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a087942_R1_H2_R1_H1_R1

open ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Even m → 10 ^ 12 ≤ m →
    (m : ℝ) / 2 ≤ ∑ a ∈ Finset.range (m + 1), Λ a * Λ (m - a)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Even m → 10 ^ 12 ≤ m →
    (m : ℝ) / 2 ≤ ∑ a ∈ Finset.range (m + 1), Λ a * Λ (m - a)

theorem main : H1 → H2 → OMA.R_oeis_a087942_R1_H2_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a087942_R1_H2_R1_H1_R1
