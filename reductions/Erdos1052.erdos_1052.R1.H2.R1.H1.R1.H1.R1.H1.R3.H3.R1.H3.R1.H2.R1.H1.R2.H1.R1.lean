import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2_H1_R1

open Finset
open Finset
open Finset
open Finset
open Finset
open Finset DyadicForest

def H1 : Prop :=
  ∀ k w : ℕ, k ≤ 300 → 93 ≤ k+7 → Odd (k+7) → 3*w=2^(k+7)+1 →
    (∀ a ∈ ({25,27,33,35,59,65,83,85,91}:Finset ℕ), ¬a ∣ k+7) →
    (∀ p : ℕ, p.Prime → 3<p → p ∣ w → ¬p ∣ k+7) →
    ∀ Q : Finset ℕ,
    (∀ x, x ∈ Q ↔ ∃ z ∈ w.primeFactors.filter (3 < ·),
      Relation.ReflTransGen (fun p r : ℕ => r.Prime ∧ 3 < r ∧ r < p ∧ r ∣ p+1) z x) →
    (∀ p ∈ Q, p ∉ ({23,137,547}:Finset ℕ)) →
    (∃ d ∈ Q, d ∣ w ∧ d%3=2 ∧ (d+1).factorization 3=1) →
    w*(∏ p ∈ Q,(p+1)) ≠ 2^k*81*(∏ p ∈ Q,p)

def H2 : Prop :=
  ∀ k w : ℕ, 300 < k → 93 ≤ k+7 → Odd (k+7) → 3*w=2^(k+7)+1 →
    (∀ a ∈ ({25,27,33,35,59,65,83,85,91}:Finset ℕ), ¬a ∣ k+7) →
    (∀ p : ℕ, p.Prime → 3<p → p ∣ w → ¬p ∣ k+7) →
    ∀ Q : Finset ℕ,
    (∀ x, x ∈ Q ↔ ∃ z ∈ w.primeFactors.filter (3 < ·),
      Relation.ReflTransGen (fun p r : ℕ => r.Prime ∧ 3 < r ∧ r < p ∧ r ∣ p+1) z x) →
    (∀ p ∈ Q, p ∉ ({23,137,547}:Finset ℕ)) →
    (∃ d ∈ Q, d ∣ w ∧ d%3=2 ∧ (d+1).factorization 3=1) →
    w*(∏ p ∈ Q,(p+1)) ≠ 2^k*81*(∏ p ∈ Q,p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 k w
  by_cases hle : k ≤ 300
  · exact h1 k w hle
  · exact h2 k w (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2_H1_R1
