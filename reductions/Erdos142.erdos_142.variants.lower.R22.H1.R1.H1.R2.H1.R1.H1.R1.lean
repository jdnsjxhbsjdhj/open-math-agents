import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m N : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      N * exp (-(m : ℝ)) ≤ S.card →
        (N : ℝ) ^ 2 * exp (-(C * (m : ℝ) ^ D)) ≤
          (((S ×ˢ Finset.range (N + 1)).filter
            (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ S)).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ m N : ℕ, 1 ≤ m → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      N * exp (-(m : ℝ)) ≤ S.card →
        (N : ℝ) ^ 2 * exp (-(C * (m : ℝ) ^ D)) ≤
          (((S ×ˢ Finset.range (N + 1)).filter
            (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2_H1_R1_H1_R1
