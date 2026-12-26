import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R2

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R2_H2_R1

open Filter Real
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin N → Fin k),
      (k : ℝ) ^ N < 8 * k * A.card * log (N : ℝ) ^ 4 →
      ∃ u v d : ℕ, 0 < d ∧ ∀ t < k, ∃ w ∈ A,
        (∑ j, ((w j).val - 1)) = u + (t - 1) * d ∧
        (∑ j, (if (w j).val = 0 then 0 else 1 : ℕ)) = v + (if t = 0 then 0 else d)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin N → Fin k),
      (k : ℝ) ^ N < 8 * k * A.card * log (N : ℝ) ^ 4 →
      ∃ u v d : ℕ, 0 < d ∧ ∀ t < k, ∃ w ∈ A,
        (∑ j, ((w j).val - 1)) = u + (t - 1) * d ∧
        (∑ j, (if (w j).val = 0 then 0 else 1 : ℕ)) = v + (if t = 0 then 0 else d)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R2_H2_R1
