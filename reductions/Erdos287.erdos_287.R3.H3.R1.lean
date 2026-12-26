import OMAReductions.R_Erdos287_erdos_287_R3

/-!
Split H3 interval 38 ≤ B at B = 338.
-/

namespace OMA.R_Erdos287_erdos_287_R3_H3_R1

open Erdos287

def H1 : Prop :=
  ∀ B : ℕ, 38 ≤ B → B ≤ 338 → 1000 * B ≤ 1059 * 2 ^ 10835 →
    ∃ x : ℕ, x + 1 ≤ B ∧ 1000 * B ≤ 2718 * x ∧
      ∀ n : ℕ, (n = x ∨ n = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p

def H2 : Prop :=
  ∀ B : ℕ, 338 < B → 1000 * B ≤ 1059 * 2 ^ 10835 →
    ∃ x : ℕ, x + 1 ≤ B ∧ 1000 * B ≤ 2718 * x ∧
      ∀ n : ℕ, (n = x ∨ n = x + 1) →
        ∃ p K D : ℕ, Nat.Prime p ∧ p ∣ n ∧ B < p * (K + 1) ∧
          0 < D ∧ (∀ j ∈ Finset.Icc 1 K, j ∣ D) ∧
          (∑ j ∈ Finset.Icc 1 K, D / j) < p

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R3.H3 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 338
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_Erdos287_erdos_287_R3_H3_R1
