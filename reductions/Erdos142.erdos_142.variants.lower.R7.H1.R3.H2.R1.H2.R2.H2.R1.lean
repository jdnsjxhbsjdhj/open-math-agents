import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R2

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R2_H2_R1

open Erdos142 Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let M := 4 * 2 ^ n
    ∀ A : Finset (ZMod M), δ * (M : ℝ) ≤ (n : ℝ) ^ 2 * A.card →
      ∃ P : Finset (ZMod M × ZMod M), M < P.card ∧
        ∀ p ∈ P, ∀ i : Fin k, p.1 + (i.val : ZMod M) * p.2 ∈ A

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let M := 4 * 2 ^ n
    ∀ A : Finset (ZMod M), δ * (M : ℝ) ≤ (n : ℝ) ^ 2 * A.card →
      ∃ P : Finset (ZMod M × ZMod M), M < P.card ∧
        ∀ p ∈ P, ∀ i : Fin k, p.1 + (i.val : ZMod M) * p.2 ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3_H2_R1_H2_R2_H2_R1
