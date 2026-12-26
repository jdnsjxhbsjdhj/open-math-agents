import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ n : ℕ, k < n ∧ (k + 1).factorial ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → k + 1 < 2 * p → p ^ 2 ∣ n + 1 - p →
      (k + 1).factorial.factorization p + ((n + 1) / p - 1).factorization p ≤
        n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ n.centralBinom.factorization p)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ n : ℕ, k < n ∧ (k + 1).factorial ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → k + 1 < 2 * p → p ^ 2 ∣ n + 1 - p →
      (k + 1).factorial.factorization p + ((n + 1) / p - 1).factorization p ≤
        n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ n.centralBinom.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2_H2_R1
