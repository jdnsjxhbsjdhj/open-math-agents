import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R1

/-!
Split H1 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R1_H1_R1

open Erdos142 Filter Real
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2) *
        (log (N : ℝ)) ^ ε ≤ 1 / 8

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → (k % 7 = 3 ∨ k % 7 = 4) →
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ᶠ N : ℕ in atTop,
      (∑ L ∈ Finset.Icc (Nat.sqrt N + 1) N, (r k L : ℝ) / (L : ℝ) ^ 2) *
        (log (N : ℝ)) ^ ε ≤ 1 / 8

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R1_H2_R1_H1_R1
