import OMAReductions.R_oeis_a001043_R4

/-!
Split H4 interval 1 < m at m = 301.
-/

namespace OMA.R_oeis_a001043_R4_H4_R1

open OMA.S_oeis_a001043

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 301 → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    1 < ((c : ℚ) / (d : ℚ)) → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    1 < ((c : ℚ) / (d : ℚ)) → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → OMA.R_oeis_a001043_R4.H4 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a001043_R4_H4_R1
