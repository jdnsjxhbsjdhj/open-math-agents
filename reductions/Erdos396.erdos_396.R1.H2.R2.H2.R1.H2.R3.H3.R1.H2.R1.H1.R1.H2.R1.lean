import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (2 * k), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, n % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (2 * k), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, n % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1_H2_R1
