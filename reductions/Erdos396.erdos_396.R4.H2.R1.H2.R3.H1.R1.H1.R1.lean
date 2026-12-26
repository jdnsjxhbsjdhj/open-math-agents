import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1

/-!
Split H1 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ C : ℕ, ∀ T : ℕ, ∃ N ≥ T, ∃ S : Finset ℕ,
    N < C * S.card ∧ ∀ n ∈ S, n < N ∧ k < n ∧
      (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → 2 * k < p → Nat.log 2 N < p →
        ∀ i ≤ k, p ∣ n - i →
        ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ C : ℕ, ∀ T : ℕ, ∃ N ≥ T, ∃ S : Finset ℕ,
    N < C * S.card ∧ ∀ n ∈ S, n < N ∧ k < n ∧
      (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ p : ℕ, p.Prime → 2 * k < p → Nat.log 2 N < p →
        ∀ i ≤ k, p ∣ n - i →
        ∃ j ≥ 2, j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R1_H1_R1
