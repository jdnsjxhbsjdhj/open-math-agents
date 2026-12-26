import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1_H2_R1

open Erdos142 Filter Finset

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ¬ 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      16 * ((range N).filter fun i =>
        r k N < 16 * (A ∩ Icc (i*N+1) ((i+1)*N)).card).card ≤ N

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ¬ 5 ∣ k → ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k →
      16 * ((range N).filter fun i =>
        r k N < 16 * (A ∩ Icc (i*N+1) ((i+1)*N)).card).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R1_H2_R2_H2_R1_H2_R1
