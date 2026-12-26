import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1_H2_R1

open Erdos142 Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → k % 2 = 1 →
    Tendsto (fun j : ℕ => ∑ i ∈ Icc (j / 2) j,
      (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i) atTop (𝓝 0)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → k % 2 = 1 →
    Tendsto (fun j : ℕ => ∑ i ∈ Icc (j / 2) j,
      (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R1_H2_R1
