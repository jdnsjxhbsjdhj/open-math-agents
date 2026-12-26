import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1:
-- Splits the bounded singly-even range 50000 < m <= 100000 into three memory-safe
-- intervals of <= 8500 odd values each so every leaf verifies well below the 6 GiB CI cap.

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 50000 < m → m ≤ 67000 → Odd m → ((2 * m) ^ 4 + 1).Prime →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

def H2 : Prop :=
  ∀ m : ℕ, 67000 < m → m ≤ 84000 → Odd m → ((2 * m) ^ 4 + 1).Prime →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

def H3 : Prop :=
  ∀ m : ℕ, 84000 < m → m ≤ 100000 → Odd m → ((2 * m) ^ 4 + 1).Prime →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

theorem main : H1 → H2 → H3 → OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 h3 m hm1 hm2 hodd hp hdvd
  by_cases h67 : m ≤ 67000
  · exact h1 m hm1 h67 hodd hp hdvd
  · by_cases h84 : m ≤ 84000
    · exact h2 m (by omega) h84 hodd hp hdvd
    · exact h3 m (by omega) hm2 hodd hp hdvd

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
