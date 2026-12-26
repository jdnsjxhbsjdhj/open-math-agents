import OMAReductions.R_oeis_a003001_R1_H2_R1_H2_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_oeis_a003001_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a003001 (p10)

def H1 : Prop :=
  ∀ b c d : ℕ, b ≤ 300 → b ≥ 31 ∨ c ≥ 21 ∨ d ≥ 21 → p10^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10

def H2 : Prop :=
  ∀ b c d : ℕ, 300 < b → b ≥ 31 ∨ c ≥ 21 ∨ d ≥ 21 → p10^[10] (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b c d
  by_cases h : b ≤ 300
  · exact h1 b c d h
  · exact h2 b c d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a003001_R1_H2_R1_H2_R1_H2_R1
