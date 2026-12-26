import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1

/-!
Split H1 interval 7 ≤ k at k = 307.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1_H1_R1

open Filter Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3

def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 307 → ∃ L : ℕ, ∀ B : ℝ, 0 < B →
    ∃ T A c : ℝ, 1 < A ∧ 0 < c ∧
      ∀ (m N : ℕ) (S : Finset ℕ), 4 ≤ N →
        T + B * ((m + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        (N : ℝ) * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ A) < (S.card : ℝ) →
        ∃ (P : Fin L → Polynomial ℝ) (u v : Fin L → ℝ) (D : Finset ℕ),
          (∀ j, (P j).natDegree ≤ L) ∧
          (∀ x : ℕ, x ∈ D ↔ x ∈ Finset.Icc 1 N ∧
            ∀ j, Int.fract ((P j).eval (x : ℝ)) ∈ Set.Icc (u j) (v j)) ∧
          (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ 2) ≤ (D.card : ℝ) ∧
          2 * (D.card : ℝ) * Real.exp (-c * (m : ℝ) ^ A) < ((S ∩ D).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 307 < k → ∃ L : ℕ, ∀ B : ℝ, 0 < B →
    ∃ T A c : ℝ, 1 < A ∧ 0 < c ∧
      ∀ (m N : ℕ) (S : Finset ℕ), 4 ≤ N →
        T + B * ((m + 1 : ℕ) : ℝ) ≤ Real.log (Real.log (N : ℝ)) →
        S ⊆ Finset.Icc 1 N →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        (N : ℝ) * Real.exp (-c * ((m + 1 : ℕ) : ℝ) ^ A) < (S.card : ℝ) →
        ∃ (P : Fin L → Polynomial ℝ) (u v : Fin L → ℝ) (D : Finset ℕ),
          (∀ j, (P j).natDegree ≤ L) ∧
          (∀ x : ℕ, x ∈ D ↔ x ∈ Finset.Icc 1 N ∧
            ∀ j, Int.fract ((P j).eval (x : ℝ)) ∈ Set.Icc (u j) (v j)) ∧
          (N : ℝ) * Real.exp (-(Real.log (Real.log (N : ℝ))) ^ 2) ≤ (D.card : ℝ) ∧
          2 * (D.card : ℝ) * Real.exp (-c * (m : ℝ) ^ A) < ((S ∩ D).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 307
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R2_H2_R3_H3_R1_H1_R1
