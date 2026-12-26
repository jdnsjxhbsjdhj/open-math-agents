import OMAReductions.R_Erdos663_erdos_663_R1_H2_R1_H2_R1

/-!
Split tail 2 ≤ k at k = 302.
-/

namespace OMA.R_Erdos663_erdos_663_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ x : ℕ, primorial x ∣ ∏ i ∈ Icc 1 k, (n + i) →
      primorial x ^ (2 * m + 1) ≤ n ^ (2 * (m + 1))

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ x : ℕ, primorial x ∣ ∏ i ∈ Icc 1 k, (n + i) →
      primorial x ^ (2 * m + 1) ≤ n ^ (2 * (m + 1))

theorem main : H1 → H2 → OMA.R_Erdos663_erdos_663_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos663_erdos_663_R1_H2_R1_H2_R1_H2_R1
