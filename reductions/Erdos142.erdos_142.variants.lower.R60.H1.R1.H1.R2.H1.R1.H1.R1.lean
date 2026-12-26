import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2_H1_R1_H1_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧ ∀ (j : ℕ)
      (S : Finset (ZMod (2 ^ j))),
      A * exp (-c * (j : ℝ) ^ ε) < (S.card : ℝ) / (2 : ℝ) ^ j →
      ∃ P : Finset (ZMod (2 ^ j) × ZMod (2 ^ j)), 2 ^ j ≤ P.card ∧
        ∀ p ∈ P, p.2 ≠ 0 ∧ ∀ i : Fin k, p.1 + (i.val : ZMod (2 ^ j)) * p.2 ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ A c ε : ℝ, 0 < A ∧ 0 < c ∧ 0 < ε ∧ ∀ (j : ℕ)
      (S : Finset (ZMod (2 ^ j))),
      A * exp (-c * (j : ℝ) ^ ε) < (S.card : ℝ) / (2 : ℝ) ^ j →
      ∃ P : Finset (ZMod (2 ^ j) × ZMod (2 ^ j)), 2 ^ j ≤ P.card ∧
        ∀ p ∈ P, p.2 ≠ 0 ∧ ∀ i : Fin k, p.1 + (i.val : ZMod (2 ^ j)) * p.2 ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R2_H1_R1_H1_R1
