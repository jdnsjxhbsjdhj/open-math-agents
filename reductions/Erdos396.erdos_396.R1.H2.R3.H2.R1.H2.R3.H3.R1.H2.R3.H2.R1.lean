import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3

/-!
Split tail 17 ≤ k at k = 317.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → k ≤ 317 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p ((n - i) / p) + 1 ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

def H2 : Prop :=
  ∀ k : ℕ, 317 < k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → padicValNat p ((n - i) / p) + 1 ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 317
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R1_H2_R3_H2_R1
