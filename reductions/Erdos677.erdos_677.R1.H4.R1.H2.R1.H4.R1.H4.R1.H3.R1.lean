import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ k m n : ℕ, k ≤ 300 → 29 ≤ k → n + k ≤ m → 324 * k ≤ m →
    5 * k < 4 * n → m + k < 3 * (n + k) → (k < 432 ∨ n + 2 * k < m) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    ¬ (1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k) →
    ¬ (16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 300 < k → 29 ≤ k → n + k ≤ m → 324 * k ≤ m →
    5 * k < 4 * n → m + k < 3 * (n + k) → (k < 432 ∨ n + 2 * k < m) →
    ¬ (Finset.lcmInterval 0 (k - 1) ∣ (m - n)) →
    ¬ (1720 ≤ k ∧ m ≤ n + 3 * k ∧ k ^ 10 < m + k) →
    ¬ (16416 ≤ k ∧ m ≤ n + 4 * k ∧ k ^ 12 < m + k) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro h1 h2 k m n
  by_cases h : k ≤ 300
  · exact h1 k m n h
  · exact h2 k m n (Nat.lt_of_not_ge h)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1
