import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4_H2_R1

/-!
Split H3 at b = 300.
-/

namespace OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1

open OMA.E288R3H2A

def H1 : Prop :=
  ∀ b c d : ℕ, b ≤ 300 → 50 ≤ b → 2 * b < c → c ≤ d → 5 * d < 6 * c →
    d - c + 1 < b → (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧
        ((∀ z ∈ Finset.Icc c d, p ∣ z → z = y) → p ^ 2 ∣ p + y)) → False

def H2 : Prop :=
  ∀ b c d : ℕ, 300 < b → 50 ≤ b → 2 * b < c → c ≤ d → 5 * d < 6 * c →
    d - c + 1 < b → (∀ z ∈ Finset.Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p z ≤ b) →
    (∀ p : ℕ, p.Prime → 3 * b < 5 * p → p ≤ b →
      ∃ y ∈ Finset.Icc c d, p ∣ y ∧
        ((∀ z ∈ Finset.Icc c d, p ∣ z → z = y) → p ^ 2 ∣ p + y)) → False

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1.H3 := by
  intro h1 h2 b c d
  by_cases h : b ≤ 300
  · exact h1 b c d h
  · exact h2 b c d (Nat.lt_of_not_ge h)

end OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1_H3_R1
