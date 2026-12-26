import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ K A B γ : ℝ, 1 ≤ K ∧ 1 ≤ A ∧ 0 ≤ B ∧ 0 < γ ∧
      ∀ (N p : ℕ) [NeZero p], p.Prime → k ≤ N → 2 * N < p → p ≤ 4 * N →
        ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 0 < S.card →
          let δ : ℝ := (S.card : ℝ) / (N : ℝ)
          let g : ZMod p → ℝ := fun x =>
            (if x.val ∈ S then (1 : ℝ) else 0) -
              δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
          (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
            (1 / (p : ℝ) ^ k) *
              ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
                ∏ ω : Fin (k - 1) → Bool,
                  g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) →
          K * Real.log (3 / δ) ^ A + 1 ≤ Real.log (N : ℝ) →
          ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
            (∀ j ∈ Finset.Icc 1 M, a + j * d ∈ Finset.Icc 1 N) ∧
            (N : ℝ) * Real.exp (-K * Real.log (3 / δ) ^ A) ≤ (M : ℝ) ∧
            (γ / Real.log (3 / δ) ^ B * δ) * (M : ℝ) ≤
              ∑ j ∈ Finset.Icc 1 M, ((if a + j * d ∈ S then (1 : ℝ) else 0) - δ)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ K A B γ : ℝ, 1 ≤ K ∧ 1 ≤ A ∧ 0 ≤ B ∧ 0 < γ ∧
      ∀ (N p : ℕ) [NeZero p], p.Prime → k ≤ N → 2 * N < p → p ≤ 4 * N →
        ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → 0 < S.card →
          let δ : ℝ := (S.card : ℝ) / (N : ℝ)
          let g : ZMod p → ℝ := fun x =>
            (if x.val ∈ S then (1 : ℝ) else 0) -
              δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
          (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
            (1 / (p : ℝ) ^ k) *
              ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
                ∏ ω : Fin (k - 1) → Bool,
                  g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) →
          K * Real.log (3 / δ) ^ A + 1 ≤ Real.log (N : ℝ) →
          ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
            (∀ j ∈ Finset.Icc 1 M, a + j * d ∈ Finset.Icc 1 N) ∧
            (N : ℝ) * Real.exp (-K * Real.log (3 / δ) ^ A) ≤ (M : ℝ) ∧
            (γ / Real.log (3 / δ) ^ B * δ) * (M : ℝ) ≤
              ∑ j ∈ Finset.Icc 1 M, ((if a + j * d ∈ S then (1 : ℝ) else 0) - δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
