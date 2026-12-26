import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Split tail 1 ≤ C at C = 301.
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → C ≤ 301 → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ n : ℕ, ∀ D : Sylow 3 (Equiv.Perm (Fin n)),
    (Nat.card {H : Subgroup D // ∀ x : Fin n,
      Nat.card (MulAction.orbit (H.map D.toSubgroup.subtype) x) < C} : ℝ) ≤
      (3 : ℝ) ^ ((n : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (n : ℝ) * Real.logb 2 (max (n : ℝ) 2))

def H2 : Prop :=
  ∀ C : ℕ, 301 < C → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ n : ℕ, ∀ D : Sylow 3 (Equiv.Perm (Fin n)),
    (Nat.card {H : Subgroup D // ∀ x : Fin n,
      Nat.card (MulAction.orbit (H.map D.toSubgroup.subtype) x) < C} : ℝ) ≤
      (3 : ℝ) ^ ((n : ℝ) ^ 2 / 36) * (2 : ℝ) ^ (τ * (n : ℝ) * Real.logb 2 (max (n : ℝ) 2))

theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 C hlo
  by_cases hle : C ≤ 301
  · exact h1 C hlo hle
  · exact h2 C (by omega)

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
