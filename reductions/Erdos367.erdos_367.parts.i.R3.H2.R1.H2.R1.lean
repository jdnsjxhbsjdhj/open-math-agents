import OMAReductions.R_Erdos367_erdos_367_parts_i_R3_H2_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∀ j : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    (∏ m ∈ Finset.Ico n (n + k), m) ^ (2 * (j + 1)) ≤
      (∏ m ∈ Finset.Ico n (n + k), ∏ p ∈ m.primeFactors, p) ^ (2 * (j + 1)) *
        n ^ (2 * (j + 1) + 1)

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∀ j : ℕ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
    (∏ m ∈ Finset.Ico n (n + k), m) ^ (2 * (j + 1)) ≤
      (∏ m ∈ Finset.Ico n (n + k), ∏ p ∈ m.primeFactors, p) ^ (2 * (j + 1)) *
        n ^ (2 * (j + 1) + 1)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos367_erdos_367_parts_i_R3_H2_R1_H2_R1
