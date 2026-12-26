import OMAReductions.R_Erdos396_erdos_396_R34_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R34_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B n : ℕ, k ≤ B ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ ((k + 1)^2) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p → ∀ i ∈ Finset.range (k + 1), p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B n : ℕ, k ≤ B ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ B → p ^ ((k + 1)^2) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → B < p → ∀ i ∈ Finset.range (k + 1), p ∣ n - i →
      (¬ p ^ 2 ∣ n - i) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R34_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R34_H2_R1_H2_R1
