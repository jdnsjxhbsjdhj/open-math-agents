import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1

/-!
Split tail 17 ≤ k at k = 317.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → k ≤ 317 → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p →
        (a + j).factorization p ≤
          ∑ r ∈ Finset.Ico 1 (2 * (a + j) + 1), ((2 * (a + j)) / p ^ r - 2 * ((a + j) / p ^ r))

def H2 : Prop :=
  ∀ k : ℕ, 317 < k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 ∧
      ∀ j : ℕ, 0 < j → j ≤ k + 2 → ∀ p : ℕ, p.Prime → k + 2 < p →
        (a + j).factorization p ≤
          ∑ r ∈ Finset.Ico 1 (2 * (a + j) + 1), ((2 * (a + j)) / p ^ r - 2 * ((a + j) / p ^ r))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 317
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1_H2_R1
