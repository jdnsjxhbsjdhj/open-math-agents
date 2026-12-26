import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ¬ Nat.Prime k → ∀ᶠ m : ℕ in atTop,
    ∀ r : ℕ, r < m ^ 3 → ∀ c : ZMod (4 * 2 ^ m + 1) → Fin r,
      ∃ i, ¬ {x | c x = i}.IsAPOfLengthFree k

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ¬ Nat.Prime k → ∀ᶠ m : ℕ in atTop,
    ∀ r : ℕ, r < m ^ 3 → ∀ c : ZMod (4 * 2 ^ m + 1) → Fin r,
      ∃ i, ¬ {x | c x = i}.IsAPOfLengthFree k

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2_H1_R1_H2_R1
