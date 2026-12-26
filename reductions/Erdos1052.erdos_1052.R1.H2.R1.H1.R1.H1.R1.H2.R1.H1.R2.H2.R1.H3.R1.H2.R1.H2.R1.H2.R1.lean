import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    (Q.filter fun q => 3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) ∧
      (q+1)/2^((q+1).factorization 2) ∈ Q ∧ ((q+1)/2^((q+1).factorization 2)) % 3=1).card ≤ B

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉ ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    (Q.filter fun q => 3 ≤ (q+1).factorization 2 ∧ Odd ((q+1).factorization 2) ∧
      (q+1)/2^((q+1).factorization 2) ∈ Q ∧ ((q+1)/2^((q+1).factorization 2)) % 3=1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
