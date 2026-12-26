import OMAReductions.R_Erdos677_erdos_677_R5_H4_R1_H4_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos677_erdos_677_R5_H4_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ m n k : ℕ, m ≤ 300 → 0 < k → m ≥ n + k → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    ¬ (432 ≤ k ∧ m ≤ n + 2 * k ∧ k ^ 8 < m + k) →
    ¬ (1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k) →
    ¬ (16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k) →
    ¬ (26 ≤ k ∧ n + k ≤ k ^ 3 ∧
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ Finset.lcmInterval 0 (k - 1) ∣ p * (m - n)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ m n k : ℕ, 300 < m → 0 < k → m ≥ n + k → 5 * k < m → 5 * k < 4 * n → m + k < 3 * (n + k) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    ¬ (432 ≤ k ∧ m ≤ n + 2 * k ∧ k ^ 8 < m + k) →
    ¬ (1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k) →
    ¬ (16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k) →
    ¬ (26 ≤ k ∧ n + k ≤ k ^ 3 ∧
      ∃ p : ℕ, p.Prime ∧ p ≤ k ∧ Finset.lcmInterval 0 (k - 1) ∣ p * (m - n)) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R5_H4_R1_H4_R1.H2 := by
  intro h1 h2 m n k
  by_cases h : m ≤ 300
  · exact h1 m n k h
  · exact h2 m n k (Nat.lt_of_not_ge h)

end OMA.R_Erdos677_erdos_677_R5_H4_R1_H4_R1_H2_R1
