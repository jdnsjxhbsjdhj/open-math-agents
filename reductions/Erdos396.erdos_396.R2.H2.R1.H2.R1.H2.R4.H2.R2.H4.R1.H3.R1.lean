import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1_H3_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B D : ℕ, 2 ≤ B ∧ k < B ∧ 0 < D ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ U : ℕ, 2 ≤ U →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      D * (E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + T < D * T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → T < (2 * p) ^ U → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → ∃ d : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ d) % p)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B D : ℕ, 2 ≤ B ∧ k < B ∧ 0 < D ∧
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∀ U : ℕ, 2 ≤ U →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      D * (E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) + T < D * T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → T < (2 * p) ^ U → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → ∃ d : ℕ, p ≤ 2 * ((((M * (t + 1) - 1 - i) / p) / p ^ d) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1.H3 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R2_H4_R1_H3_R1
