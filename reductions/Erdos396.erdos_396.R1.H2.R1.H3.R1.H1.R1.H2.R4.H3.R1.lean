import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4

/-!
Split H3 interval 17 ≤ k at k = 317.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4_H3_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → k ≤ 317 → ∃ B : ℕ, k + 2 ≤ B ∧
    ∀ M : ℕ, k + 3 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 2) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, ∀ i : ℕ, i ≤ k + 1 → ∀ p : ℕ, p.Prime → B < p →
          p ∣ M * (t + 1) - 1 - i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p ^ r) % p)

def H2 : Prop :=
  ∀ k : ℕ, 317 < k → ∃ B : ℕ, k + 2 ≤ B ∧
    ∀ M : ℕ, k + 3 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧
        (k + 2) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
        ∀ t ∈ S, ∀ i : ℕ, i ≤ k + 1 → ∀ p : ℕ, p.Prime → B < p →
          p ∣ M * (t + 1) - 1 - i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 317
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R4_H3_R1
