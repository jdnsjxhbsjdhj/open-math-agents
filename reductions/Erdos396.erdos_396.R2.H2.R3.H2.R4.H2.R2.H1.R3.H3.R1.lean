import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3

/-!
Split H3 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3_H3_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ K : ℕ, 0 < K ∧
    ∀ M : ℕ, k + 1 < M →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        T ≤ K * ((range T).filter fun t =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime →
            p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * T).card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ K : ℕ, 0 < K ∧
    ∀ M : ℕ, k + 1 < M →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        T ≤ K * ((range T).filter fun t =>
          ∀ i ≤ k, ∀ p : ℕ, p.Prime →
            p ∣ M * (t + 1) - 1 - i → 2 * K * p ^ 2 ≤ M * T).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3.H3 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2_H1_R3_H3_R1
