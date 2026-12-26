import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ S : Set ℕ, S.IsAPOfLengthFree k →
    Summable (fun a : S ↦ ((a.val : ℕ) : ℝ)⁻¹)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ S : Set ℕ, S.IsAPOfLengthFree k →
    Summable (fun a : S ↦ ((a.val : ℕ) : ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1_H1_R1_H1_R1
