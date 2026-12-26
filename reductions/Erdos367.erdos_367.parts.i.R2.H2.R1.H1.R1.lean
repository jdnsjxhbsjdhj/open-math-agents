import OMAReductions.R_Erdos367_erdos_367_parts_i_R2_H2_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ s : Finset ℕ, s ⊆ Finset.Ico n (n + k) → s.card ≤ 3 →
      (∏ m ∈ s, Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ s : Finset ℕ, s ⊆ Finset.Ico n (n + k) → s.card ≤ 3 →
      (∏ m ∈ s, Erdos367.B 2 m) ^ r ≤ n ^ (2 * r + 1)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1_H1_R1
