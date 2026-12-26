import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1

/-!
Split H2 at C = 300.
-/

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ C : ℕ, C ≤ 300 → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))),
    IsPGroup 2 D →
    (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
    (Nat.card (Subgroup D) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + τ * (n : ℝ) * Real.logb 2 (n : ℝ))

def H2 : Prop :=
  ∀ C : ℕ, 300 < C → ∃ τ : ℝ, 0 ≤ τ ∧ ∀ (n : ℕ) (D : Subgroup (Equiv.Perm (Fin n))),
    IsPGroup 2 D →
    (∀ x : Fin n, Nat.card (MulAction.orbit D x) < C) →
    (Nat.card (Subgroup D) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + τ * (n : ℝ) * Real.logb 2 (n : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 C
  by_cases hle : C ≤ 300
  · exact h1 C hle
  · exact h2 C (by omega)

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
