import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3

/-!
Split H4 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3_H4_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (M * (t + 1) - 1 - i < p ^ 2 → p * (p + 1) ≤ 2 * (M * (t + 1) - 1 - i)) ∧
        (p ^ 2 ≤ M * (t + 1) - 1 - i →
          (Nat.digits p (2 * ((M * (t + 1) - 1 - i) / p))).sum <
            2 * (Nat.digits p ((M * (t + 1) - 1 - i) / p)).sum)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (M * (t + 1) - 1 - i < p ^ 2 → p * (p + 1) ≤ 2 * (M * (t + 1) - 1 - i)) ∧
        (p ^ 2 ≤ M * (t + 1) - 1 - i →
          (Nat.digits p (2 * ((M * (t + 1) - 1 - i) / p))).sum <
            2 * (Nat.digits p ((M * (t + 1) - 1 - i) / p)).sum)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3.H4 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3_H4_R1
