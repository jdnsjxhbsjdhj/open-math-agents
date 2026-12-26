import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k h : ℕ, k ≤ 300 → Even k → 4 ≤ k → Even h → 2 ≤ h → ∃ B : ℕ,
    ∀ a : ℕ, a % 4 = 2 → 18 ≤ a → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) → (∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ)) →
      (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
        2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p) → S.card ≤ B

def H2 : Prop :=
  ∀ k h : ℕ, 300 < k → Even k → 4 ≤ k → Even h → 2 ≤ h → ∃ B : ℕ,
    ∀ a : ℕ, a % 4 = 2 → 18 ≤ a → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) → (∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ)) →
      (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
        2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p) → S.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H2_R1.H1 := by
  intro h1 h2 k h
  by_cases hle : k ≤ 300
  · exact h1 k h hle
  · exact h2 k h (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H2_R1_H1_R1
