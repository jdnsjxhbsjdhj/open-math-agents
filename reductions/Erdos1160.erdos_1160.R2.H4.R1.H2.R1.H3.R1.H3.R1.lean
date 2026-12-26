import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ a p m : ℕ, a ≤ 300 → 2 ≤ a → p.Prime → Odd p → p ^ 3 < 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ a p m : ℕ, 300 < a → 2 ≤ a → p.Prime → Odd p → p ^ 3 < 2 ^ a →
    3 ≤ m → 2 ^ (m - 1) < 2 ^ a * p → 2 ^ a * p < 2 ^ m →
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 a p m
  by_cases h : a ≤ 300
  · exact h1 a p m h
  · exact h2 a p m (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R1_H3_R1_H3_R1
