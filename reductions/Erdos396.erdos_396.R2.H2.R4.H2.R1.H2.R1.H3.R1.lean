import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1_H3_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∃ T : ℕ, ∃ S : Finset ℕ,
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
    ∀ t ∈ S, 0 < t ∧ t ≤ T ∧ ∀ i ∈ Icc 1 (k + 1),
      ∀ p ∈ (M * t - i).primeFactors, B < p →
        p ∣ Nat.centralBinom ((M * t - i) / p)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) → ∃ T : ℕ, ∃ S : Finset ℕ,
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card ∧
    ∀ t ∈ S, 0 < t ∧ t ≤ T ∧ ∀ i ∈ Icc 1 (k + 1),
      ∀ p ∈ (M * t - i).primeFactors, B < p →
        p ∣ Nat.centralBinom ((M * t - i) / p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1.H3 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R1_H3_R1
