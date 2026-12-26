import OMAReductions.R_Erdos542_erdos_542_variants_one_add_little_o_R3

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, Erdos542.IsLcmFree n A →
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / ((k : ℝ) + 1)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℕ, Erdos542.IsLcmFree n A →
    ∑ a ∈ A, (1 : ℝ) / a ≤ 1 + 1 / ((k : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R3_H2_R1
