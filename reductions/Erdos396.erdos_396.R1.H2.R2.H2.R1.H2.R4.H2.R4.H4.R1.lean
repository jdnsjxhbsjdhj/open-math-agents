import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R4

/-!
Split H4 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R4_H4_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ n : ℕ, k + 1 ≤ n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ n : ℕ, k + 1 ≤ n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R4.H4 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R4_H4_R1
