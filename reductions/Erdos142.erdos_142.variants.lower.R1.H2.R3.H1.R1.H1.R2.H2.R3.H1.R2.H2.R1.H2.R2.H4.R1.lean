import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2

/-!
Split H4 interval 6 ≤ k at k = 306.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2_H4_R1

def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k ≤ 306 → ∃ (C c : ℝ) (B q : ℕ), 2 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ), 48 ≤ N →
      A ⊆ Finset.range N → 0 < A.card → A.card < N → 2 * k * A.card ≤ (2 * k - 1) * N →
      0 < Real.log ((N : ℝ) / (A.card : ℝ)) →
      Nat.Prime p → k * N < p → p ≤ 2 * k * N →
      A.card ≤ (∑ r ∈ Finset.range 3, ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card) + 2 →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (∀ r < 3,
        (((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card : ℝ) / ((N / 3 : ℕ) : ℝ) <
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ))) →
      (((A.card : ℝ) / (N : ℝ)) ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
            ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 306 < k → ∃ (C c : ℝ) (B q : ℕ), 2 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N p : ℕ) [NeZero p] (A : Finset ℕ), 48 ≤ N →
      A ⊆ Finset.range N → 0 < A.card → A.card < N → 2 * k * A.card ≤ (2 * k - 1) * N →
      0 < Real.log ((N : ℝ) / (A.card : ℝ)) →
      Nat.Prime p → k * N < p → p ≤ 2 * k * N →
      A.card ≤ (∑ r ∈ Finset.range 3, ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card) + 2 →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (∀ r < 3,
        (((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card : ℝ) / ((N / 3 : ℕ) : ℝ) <
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ))) →
      (((A.card : ℝ) / (N : ℝ)) ^ k / (128 * (k : ℝ) ^ 4)) ^ (2 ^ (k - 1)) * (p : ℝ) ^ k ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, ∏ ω : Fin (k - 1) → Bool,
            ((if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val ∈ A then (1 : ℝ) else 0) -
              ((A.card : ℝ) / (N : ℝ)) *
                (if (x + ∑ j : Fin (k - 1), if ω j then h j else 0).val < N then (1 : ℝ) else 0)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H4 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 306
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2_H4_R1
