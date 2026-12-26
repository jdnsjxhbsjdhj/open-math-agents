import OMAReductions.R_oeis_a087942_R1_H2_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_oeis_a087942_R1_H2_R1_H3_R1

open ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Even m → 4 ≤ m → m < 10 ^ 12 →
    ∃ a ∈ Finset.range (m / 2 + 1), a.Prime ∧ (m - a).Prime

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Even m → 4 ≤ m → m < 10 ^ 12 →
    ∃ a ∈ Finset.range (m / 2 + 1), a.Prime ∧ (m - a).Prime

theorem main : H1 → H2 → OMA.R_oeis_a087942_R1_H2_R1.H3 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a087942_R1_H2_R1_H3_R1
