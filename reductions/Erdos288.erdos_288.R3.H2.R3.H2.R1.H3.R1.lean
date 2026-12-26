import OMAReductions.R_Erdos288_erdos_288_R3_H2_R3_H2_R1

/-!
Split H3 at b = 300.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1

def H1 : Prop :=
  ∀ b c d : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < c → c ≤ d → 3 * (d - c) < 2 * b →
    2 * b * (2 * b - 3) ≤ 9 * d →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p ∧
      ∀ y ∈ Finset.Icc c d, ¬ p ^ 2 ∣ p + y

def H2 : Prop :=
  ∀ b c d : ℕ, 300 < b → 50 ≤ b → 2 * b < c → c ≤ d → 3 * (d - c) < 2 * b →
    2 * b * (2 * b - 3) ≤ 9 * d →
    (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    ∃ p : ℕ, p.Prime ∧ p ≤ b ∧ 2 * b < 3 * p ∧
      ∀ y ∈ Finset.Icc c d, ¬ p ^ 2 ∣ p + y

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1.H3 := by
  intro h1 h2 b c d
  by_cases h : b ≤ 300
  · exact h1 b c d h
  · exact h2 b c d (Nat.lt_of_not_ge h)

end OMA.R_Erdos288_erdos_288_R3_H2_R3_H2_R1_H3_R1
