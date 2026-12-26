import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R1

/-!
Split H1 interval 6 ≤ k at k = 306.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R1_H1_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → ∃ C : ℝ, 1 ≤ C ∧ ∃ D : ℕ, ∀ m J : ℕ,
    ∑ i ∈ Finset.range J, (i : ℝ) ^ m * ((r k (4 ^ i) : ℝ) / 4 ^ i) ≤
      C ^ (m + 1) * (m.factorial : ℝ) ^ D

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → ∃ C : ℝ, 1 ≤ C ∧ ∃ D : ℕ, ∀ m J : ℕ,
    ∑ i ∈ Finset.range J, (i : ℝ) ^ m * ((r k (4 ^ i) : ℝ) / 4 ^ i) ≤
      C ^ (m + 1) * (m.factorial : ℝ) ^ D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R1_H1_R1
