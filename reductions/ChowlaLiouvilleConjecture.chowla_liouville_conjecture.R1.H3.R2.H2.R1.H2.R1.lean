import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    ∀ p : ℕ, p.Prime →
      Filter.Tendsto
        (fun M : ℕ =>
          (∑ m ∈ Finset.Icc 1 M,
            (ArithmeticFunction.liouville m : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (m + g i) : ℝ)) / (M : ℝ) +
          (∑ r ∈ Finset.Ico 1 p, ∑ m ∈ Finset.range M,
            (ArithmeticFunction.liouville (p * m + r) : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * g i + r) : ℝ)) /
            (((p - 1 : ℕ) : ℝ) * (M : ℝ)))
        Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    ∀ p : ℕ, p.Prime →
      Filter.Tendsto
        (fun M : ℕ =>
          (∑ m ∈ Finset.Icc 1 M,
            (ArithmeticFunction.liouville m : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (m + g i) : ℝ)) / (M : ℝ) +
          (∑ r ∈ Finset.Ico 1 p, ∑ m ∈ Finset.range M,
            (ArithmeticFunction.liouville (p * m + r) : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * g i + r) : ℝ)) /
            (((p - 1 : ℕ) : ℝ) * (M : ℝ)))
        Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1_H2_R1
