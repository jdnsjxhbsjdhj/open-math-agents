import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ b c d : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < c → c ≤ d → d - c < b →
    2 * b ≤ 3 * (d - c) →
    ∃ z ∈ Finset.Icc c d, ∃ p : ℕ, p.Prime ∧ b < p ^ padicValNat p z

def H2 : Prop :=
  ∀ b c d : ℕ, 300 < b → 50 ≤ b → 2 * b < c → c ≤ d → d - c < b →
    2 * b ≤ 3 * (d - c) →
    ∃ z ∈ Finset.Icc c d, ∃ p : ℕ, p.Prime ∧ b < p ^ padicValNat p z

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 b c d
  by_cases h : b ≤ 300
  · exact h1 b c d h
  · exact h2 b c d (Nat.lt_of_not_ge h)

end OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H2_R1
