import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        (∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial (k + 1) → p ^ 2 ≤ 2 * n) ∧
        (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ n → p ∣ n.descFactorial (k + 1) →
          p ∣ Nat.centralBinom n)

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        (∀ p : ℕ, p.Prime → B < p → p ∣ n.descFactorial (k + 1) → p ^ 2 ≤ 2 * n) ∧
        (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ n → p ∣ n.descFactorial (k + 1) →
          p ∣ Nat.centralBinom n)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R2_H2_R1_H1_R2_H2_R1
