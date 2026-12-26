import OMAReductions.R_oeis_a242483_R2_H1_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a242483_R2_H1_R1_H3_R1

open OMA.S_oeis_a242483

def H1 : Prop :=
  ∀ p e m : ℕ, p ≤ 300 → p.Prime → p % 4 = 1 → e % 4 = 1 → Odd m → 1 < m → ¬ p ∣ m →
    sigma (p ^ e * m ^ 2) ≠ 2 * (p ^ e * m ^ 2)

def H2 : Prop :=
  ∀ p e m : ℕ, 300 < p → p.Prime → p % 4 = 1 → e % 4 = 1 → Odd m → 1 < m → ¬ p ∣ m →
    sigma (p ^ e * m ^ 2) ≠ 2 * (p ^ e * m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a242483_R2_H1_R1.H3 := by
  intro h1 h2 p e m
  by_cases h : p ≤ 300
  · exact h1 p e m h
  · exact h2 p e m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a242483_R2_H1_R1_H3_R1
