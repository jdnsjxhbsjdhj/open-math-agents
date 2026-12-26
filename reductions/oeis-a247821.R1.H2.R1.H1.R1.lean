import OMAReductions.R_oeis_a247821_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a247821_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m r : ℕ, m ≤ 300 → Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r →
    sigma 1 m = r ^ 2 → ¬ r ∣ m → ¬ 3 ∣ r - 1 → ¬ (sigma 1 (r ^ 2)).Prime

def H2 : Prop :=
  ∀ m r : ℕ, 300 < m → Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r →
    sigma 1 m = r ^ 2 → ¬ r ∣ m → ¬ 3 ∣ r - 1 → ¬ (sigma 1 (r ^ 2)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a247821_R1_H2_R1.H1 := by
  intro h1 h2 m r
  by_cases hle : m ≤ 300
  · exact h1 m r hle
  · exact h2 m r (by omega)

end OMA.R_oeis_a247821_R1_H2_R1_H1_R1
