import OMAReductions.R_oeis_a006521_R1_H1_R1

/-!
Split H3 interval 50000 < p at p = 51000.
-/

namespace OMA.R_oeis_a006521_R1_H1_R1_H3_R1

open OMA.R_oeis_a006521_R1

def H1 : Prop :=
  ∀ p : ℕ, 50000 < p → p ≤ 51000 → p.Prime → p % 8 = 3 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → ¬ p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

def H2 : Prop :=
  ∀ p : ℕ, 51000 < p → p.Prime → p % 8 = 3 → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    orderOf (2 : ZMod p) % 4 = 2 →
    ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → ¬ p ∣ n → n ∣ 2 ^ n + 1 → ¬ p ∣ 2 ^ n + 1

theorem main : H1 → H2 → OMA.R_oeis_a006521_R1_H1_R1.H3 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 51000
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a006521_R1_H1_R1_H3_R1
