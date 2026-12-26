import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R2

/-!
Split H1 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R2_H1_R1

open Finset Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ D : ℕ, 0 < D ∧
    ∀ (t : ℝ) (N : ℕ) (A : Finset ℕ),
      2 ≤ t → A ⊆ range N → t ^ D ≤ log (N : ℝ) →
      exp (-(t ^ 2)) * (N : ℝ) ≤ (A.card : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
      ∃ (r R : ℕ) (freq : Fin r → ℝ) (inner outer : Finset ℤ),
        0 < R ∧ (r : ℝ) ≤ t ^ D ∧ log (R : ℝ) ≤ t ^ D ∧ 0 < outer.card ∧
        (∀ x ∈ inner, ∀ u : ℕ, u ≤ N →
          (∀ j, ∃ z : ℤ, |freq j * (u : ℝ) - (z : ℝ)| ≤ 1 / (R : ℝ)) →
          x - (u : ℤ) ∈ outer) ∧
        exp (-t) * (outer.card : ℝ) ≤
          (((A.image fun x : ℕ => (x : ℤ)) ∩ inner).card : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ D : ℕ, 0 < D ∧
    ∀ (t : ℝ) (N : ℕ) (A : Finset ℕ),
      2 ≤ t → A ⊆ range N → t ^ D ≤ log (N : ℝ) →
      exp (-(t ^ 2)) * (N : ℝ) ≤ (A.card : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
      ∃ (r R : ℕ) (freq : Fin r → ℝ) (inner outer : Finset ℤ),
        0 < R ∧ (r : ℝ) ≤ t ^ D ∧ log (R : ℝ) ≤ t ^ D ∧ 0 < outer.card ∧
        (∀ x ∈ inner, ∀ u : ℕ, u ≤ N →
          (∀ j, ∃ z : ℤ, |freq j * (u : ℝ) - (z : ℝ)| ≤ 1 / (R : ℝ)) →
          x - (u : ℤ) ∈ outer) ∧
        exp (-t) * (outer.card : ℝ) ≤
          (((A.image fun x : ℕ => (x : ℤ)) ∩ inner).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R2_H1_R1
