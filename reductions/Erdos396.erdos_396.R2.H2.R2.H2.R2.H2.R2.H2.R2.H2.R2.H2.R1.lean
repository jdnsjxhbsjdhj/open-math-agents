import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1) / p) % p ^ j))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → ∀ i ≤ k, p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1) / p) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R1
