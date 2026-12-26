import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R1

/-!
Split tail 4 ≤ h at h = 304.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ h : ℕ, 4 ≤ h → h ≤ 304 → 16 ∣ h → ∃ B : ℕ, ∀ a : ℕ, a % 4 = 2 → 18 ≤ a →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ∉ ({3, 5, 19, 181} : Finset ℕ)) →
      1448 * (2 ^ a + 1) * (1 + 181 ^ h) * (∏ p ∈ T, (p + 1)) =
        1805 * 2 ^ a * 181 ^ h * (∏ p ∈ T, p) → a ≤ B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in

def H2 : Prop :=
  ∀ h : ℕ, 304 < h → 16 ∣ h → ∃ B : ℕ, ∀ a : ℕ, a % 4 = 2 → 18 ≤ a →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ∉ ({3, 5, 19, 181} : Finset ℕ)) →
      1448 * (2 ^ a + 1) * (1 + 181 ^ h) * (∏ p ∈ T, (p + 1)) =
        1805 * 2 ^ a * 181 ^ h * (∏ p ∈ T, p) → a ≤ B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R1.H2 := by
  intro h1 h2 h hlo
  by_cases hle : h ≤ 304
  · exact h1 h hlo hle
  · exact h2 h (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R1_H2_R1
