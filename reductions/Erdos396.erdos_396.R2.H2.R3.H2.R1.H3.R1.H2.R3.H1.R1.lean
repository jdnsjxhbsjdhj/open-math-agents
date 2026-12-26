import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k c : ℕ, k ≤ 300 → 1 ≤ c → ∃ B₁ : ℕ, 2 * k + 2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) <
          ((range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card

def H2 : Prop :=
  ∀ k c : ℕ, 300 < k → 1 ≤ c → ∃ B₁ : ℕ, 2 * k + 2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) <
          ((range T).filter fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3.H1 := by
  intro h1 h2 k c
  by_cases hle : k ≤ 300
  · exact h1 k c hle
  · exact h2 k c (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R3_H1_R1
