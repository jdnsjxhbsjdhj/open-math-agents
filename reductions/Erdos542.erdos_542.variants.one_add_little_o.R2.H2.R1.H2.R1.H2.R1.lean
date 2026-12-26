import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R1

/-!
Split tail 301 ≤ K at K = 601.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ K : ℕ, 301 ≤ K → K ≤ 601 → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → (∀ a ∈ A, n < K * a) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η

def H2 : Prop :=
  ∀ K : ℕ, 601 < K → ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ A : Finset ℕ, Erdos542.IsLcmFree n A → (∀ a ∈ A, n < K * a) →
      ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + η

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 K hlo
  by_cases hle : K ≤ 601
  · exact h1 K hlo hle
  · exact h2 K (by omega)

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R2_H2_R1_H2_R1_H2_R1
