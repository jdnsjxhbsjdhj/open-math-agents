import OMAReductions.R_Erdos396_erdos_396_R7_H2_R1

/-!
Split H4 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R7_H2_R1_H4_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B n : ℕ, k + 1 ≤ B ∧ k < n ∧
    (k + 1).factorial * (∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → B < p → p ≤ n →
      ∀ i ≤ k, p ∣ n - i →
        (p - 1) * padicValNat p (n - i) + (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B n : ℕ, k + 1 ≤ B ∧ k < n ∧
    (k + 1).factorial * (∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → B < p → p ≤ n →
      ∀ i ≤ k, p ∣ n - i →
        (p - 1) * padicValNat p (n - i) + (Nat.digits p (2 * n)).sum ≤ 2 * (Nat.digits p n).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R7_H2_R1.H4 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R7_H2_R1_H4_R1
