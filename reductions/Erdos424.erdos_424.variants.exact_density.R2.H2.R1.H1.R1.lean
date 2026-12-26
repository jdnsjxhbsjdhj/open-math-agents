import OMAReductions.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1

/-!
Split H1 interval 0 < M at M = 300.
-/

namespace OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ M : ℕ, 0 < M → M ≤ 300 → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    (M : ℤ) * |((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℤ) * n -
      ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℤ) * N| ≤ (N : ℤ) * n

def H2 : Prop :=
  ∀ M : ℕ, 300 < M → ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    (M : ℤ) * |((Erdos424.generatedSet ∩ Set.Iio N).ncard : ℤ) * n -
      ((Erdos424.generatedSet ∩ Set.Iio n).ncard : ℤ) * N| ≤ (N : ℤ) * n

theorem main : H1 → H2 → OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1.H1 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 300
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_Erdos424_erdos_424_variants_exact_density_R2_H2_R1_H1_R1
