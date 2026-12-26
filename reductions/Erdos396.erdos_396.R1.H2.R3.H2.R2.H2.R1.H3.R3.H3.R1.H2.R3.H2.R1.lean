import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R3

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R3_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p ((n - i) / p) + 1 ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p ((n - i) / p) + 1 ≤
        ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
          fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p ((n - i) / p) + 1 ≤
        ((Finset.Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p ((n - i) / p) + 1 ≤
        ((Finset.Ico 1 (Nat.log p ((n - i) / p ^ padicValNat p (n - i)) + 2)).filter
          fun j => p ≤ 2 * ((((n - i) / p ^ padicValNat p (n - i)) / p ^ (j - 1)) % p)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R3.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R3_H3_R1_H2_R3_H2_R1
