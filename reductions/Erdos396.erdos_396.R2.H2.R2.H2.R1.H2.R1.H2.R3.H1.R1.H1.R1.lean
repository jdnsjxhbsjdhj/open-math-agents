import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ D B₀ : ℕ, 0 < D ∧ ∀ B : ℕ, B₀ ≤ B → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧
      T ≤ D * ((range T).filter fun t => T ≤ 2 * t ∧
        ∀ p : ℕ, p.Prime → B < p →
          p ∣ (∏ i ∈ range (k + 1), (M * (t + 1) - 1 - i)) → p ^ 2 ≤ M * T).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ D B₀ : ℕ, 0 < D ∧ ∀ B : ℕ, B₀ ≤ B → 2 * k + 2 ≤ B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T : ℕ, T₀ ≤ T ∧
      T ≤ D * ((range T).filter fun t => T ≤ 2 * t ∧
        ∀ p : ℕ, p.Prime → B < p →
          p ∣ (∏ i ∈ range (k + 1), (M * (t + 1) - 1 - i)) → p ^ 2 ≤ M * T).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1_H1_R1
