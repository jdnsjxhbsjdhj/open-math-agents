import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

/-!
Split H4 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3_H4_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    M.primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime →
    M.primeFactors.card ≤ B - 1 →
    (∀ q : ℕ, q.Prime → B < q → Nat.Coprime q M ∧ M.factorization q = 0) →
    (∃ p ∈ M.primeFactors, p ≤ B) →
    (∏ p ∈ M.primeFactors, p ^ M.factorization p) = M →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    M.primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime →
    M.primeFactors.card ≤ B - 1 →
    (∀ q : ℕ, q.Prime → B < q → Nat.Coprime q M ∧ M.factorization q = 0) →
    (∃ p ∈ M.primeFactors, p ≤ B) →
    (∏ p ∈ M.primeFactors, p ^ M.factorization p) = M →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H4 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3_H4_R1
