import OMAReductions.R_oeis_a236673_R1

namespace OMA.R_oeis_a236673_R1_H2_R1

/-- Pandigital property of `3^k` across `10000 < k ≤ 10005`, certified via modular decimal suffix extraction modulo `10^60`. -/
def H1 : Prop :=
  ∀ k : ℕ, 10000 < k → k ≤ 10005 → OMA.S_oeis_a236673.IsPandigitalPow3 k

/-- Remaining open tail `10005 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 10005 < k → OMA.S_oeis_a236673.IsPandigitalPow3 k

theorem main : H1 → H2 → OMA.R_oeis_a236673_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10005
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_oeis_a236673_R1_H2_R1
