import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R2_H1_R1

open Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 2 = 1 → ∃ C : ℝ, ∀ m : ℕ,
    ∀ A : Finset (ZMod (2 * 2 ^ m)),
      (¬ ∃ a d : ZMod (2 * 2 ^ m),
        Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod (2 * 2 ^ m)) * d) ∧
        ∀ i : Fin k, a + (i.val : ZMod (2 * 2 ^ m)) * d ∈ A) →
      (A.card : ℝ) * (m : ℝ) ^ 2 ≤ C * (2 : ℝ) ^ m

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 2 = 1 → ∃ C : ℝ, ∀ m : ℕ,
    ∀ A : Finset (ZMod (2 * 2 ^ m)),
      (¬ ∃ a d : ZMod (2 * 2 ^ m),
        Function.Injective (fun i : Fin k ↦ a + (i.val : ZMod (2 * 2 ^ m)) * d) ∧
        ∀ i : Fin k, a + (i.val : ZMod (2 * 2 ^ m)) * d ∈ A) →
      (A.card : ℝ) * (m : ℝ) ^ 2 ≤ C * (2 : ℝ) ^ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R3_H1_R2_H1_R2_H1_R1
