import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H1_R1

/-!
Split tail 3 ≤ k at k = 303.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    Filter.Tendsto
      (fun m : ℕ =>
        (∑ n ∈ Finset.Icc 1 (m ^ 2),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / ((m ^ 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    Filter.Tendsto
      (fun m : ℕ =>
        (∑ n ∈ Finset.Icc 1 (m ^ 2),
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / ((m ^ 2 : ℕ) : ℝ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H1_R1_H2_R1
