import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1

/-!
Split tail 2 ≤ k at k = 302.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 302 → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∃ u : ℕ → ℕ, 1 ≤ u 0 ∧ StrictMono u ∧
      Filter.Tendsto (fun m : ℕ => (u (m + 1) : ℝ) / (u m : ℝ)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun m : ℕ =>
          (∑ n ∈ Finset.Icc 1 (u m),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (u m : ℝ))
        Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ k : ℕ, 302 < k → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∃ u : ℕ → ℕ, 1 ≤ u 0 ∧ StrictMono u ∧
      Filter.Tendsto (fun m : ℕ => (u (m + 1) : ℝ) / (u m : ℝ)) Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun m : ℕ =>
          (∑ n ∈ Finset.Icc 1 (u m),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (u m : ℝ))
        Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 302
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1_H1_R1_H2_R1
