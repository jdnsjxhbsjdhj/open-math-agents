import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6

/-!
Split H3 at K = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6_H3_R1

open Finset

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        ((Finset.range (Nat.log p ((n - i) / p) + 1)).filter
          (fun r => p ≤ 2 * ((((n - i) / p) / p ^ r) % p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6.H3 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R6_H3_R1
