import OMAReductions.R_oeis_a236481_R1

namespace OMA.R_oeis_a236481_R1_H2_R1

open OMA.S_oeis_a236481

/-- Unconditionally discharges `M = 1` via `a = 2` (`(G^[2]) 4 = 7 < (prime^[2]) 2 + 2 + 2^1 = 9`). -/
def H1 : Prop :=
  ∃ a : ℕ, 2 ≤ a ∧
    ((fun y => prime (y - 1))^[2 * 1]) (a + 2) < (prime^[2 * 1]) a + 2 + 2 ^ 1

/-- Remaining prime-chain lengths `2 ≤ M`. -/
def H2 : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∃ a : ℕ, 2 ≤ a ∧
    ((fun y => prime (y - 1))^[2 * M]) (a + 2) < (prime^[2 * M]) a + 2 + 2 ^ M

theorem main : H1 → H2 → OMA.R_oeis_a236481_R1.H2 := by
  intro h1 h2 M hM
  by_cases h1eq : M = 1
  · subst h1eq
    exact h1
  · exact h2 M (by omega)

end OMA.R_oeis_a236481_R1_H2_R1
