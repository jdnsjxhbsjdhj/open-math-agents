import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1

open Filter Finset

def H1 : Prop :=
  ∀ k N : ℕ, k ≤ 300 → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

def H2 : Prop :=
  ∀ k N : ℕ, 300 < k → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k N
  by_cases hle : k ≤ 300
  · exact h1 k N hle
  · exact h2 k N (by omega)

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1
