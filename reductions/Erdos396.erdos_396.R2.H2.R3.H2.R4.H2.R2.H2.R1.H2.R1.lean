import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ c B₂ : ℕ, 1 ≤ c ∧ 2 * k + 2 ≤ B₂ ∧
    ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
        ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card ≤
        c * ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            (M * (t + 1) - 1) % p = i →
              ∃ j : ℕ, 2 ≤ j ∧
                p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ c B₂ : ℕ, 1 ≤ c ∧ 2 * k + 2 ≤ B₂ ∧
    ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
        ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card ≤
        c * ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            (M * (t + 1) - 1) % p = i →
              ∃ j : ℕ, 2 ≤ j ∧
                p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H2_R1_H2_R1
