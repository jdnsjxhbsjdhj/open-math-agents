import OMAReductions.R_oeis_a001043_R1_H2_R1

/-!
Split H1 at c = 300.
-/

namespace OMA.R_oeis_a001043_R1_H2_R1_H1_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ c d : ℕ, c ≤ 300 → 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ c d : ℕ, 300 < c → 0 < c → 0 < d → Odd d → HasPrimeBlockExpansion 3 ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R1_H2_R1.H1 := by
  intro h1 h2 c d
  by_cases hle : c ≤ 300
  · exact h1 c d hle
  · exact h2 c d (by omega)

end OMA.R_oeis_a001043_R1_H2_R1_H1_R1
