import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H2_R1

/-!
Split H2 at K₁ = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H2_R1_H2_R1

open Finset Real

def H1 : Prop :=
  ∀ K₁ : ℕ, K₁ ≤ 300 → ∃ (C c : ℝ) (B q : ℕ),
      ∀ k : ℕ,
      6 ≤ k →
      k ≤ K₁ →
      1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

def H2 : Prop :=
  ∀ K₁ : ℕ, 300 < K₁ → ∃ (C c : ℝ) (B q : ℕ),
      ∀ k : ℕ,
      6 ≤ k →
      k ≤ K₁ →
      1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H2_R1.H2 := by
  intro h1 h2 K₁
  by_cases hle : K₁ ≤ 300
  · exact h1 K₁ hle
  · exact h2 K₁ (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H2_R1_H2_R1
