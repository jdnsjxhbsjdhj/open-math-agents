import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R2

/-!
Split H1 interval 4 ≤ h at h = 304.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R2_H1_R1

def H1 : Prop :=
  ∀ h : ℕ, 4 ≤ h → h ≤ 304 → h % 4 = 2 → ∃ B : ℕ, ∀ a : ℕ, a % 4 = 2 → 18 ≤ a →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ∉ ({3, 5, 8191, 16381, 19, 181} : Finset ℕ)) →
      23724032 * (2 ^ a + 1) * (1 + 181 ^ h) * (∏ p ∈ T, (p + 1)) =
        29567705 * 2 ^ a * 181 ^ h * (∏ p ∈ T, p) → a ≤ B

def H2 : Prop :=
  ∀ h : ℕ, 304 < h → h % 4 = 2 → ∃ B : ℕ, ∀ a : ℕ, a % 4 = 2 → 18 ≤ a →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ∉ ({3, 5, 8191, 16381, 19, 181} : Finset ℕ)) →
      23724032 * (2 ^ a + 1) * (1 + 181 ^ h) * (∏ p ∈ T, (p + 1)) =
        29567705 * 2 ^ a * 181 ^ h * (∏ p ∈ T, p) → a ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R2.H1 := by
  intro h1 h2 h hlo
  by_cases hle : h ≤ 304
  · exact h1 h hlo hle
  · exact h2 h (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R2_H1_R1
