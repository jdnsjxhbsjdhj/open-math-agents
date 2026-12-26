import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4

/-!
Split H1 interval 1 ≤ a at a = 301.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4_H1_R1

open Filter Topology Finset

def H1 : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ 301 → Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ)) /
            (N : ℝ))
      Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ a : ℕ, 301 < a → Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + a) : ℝ)) /
            (N : ℝ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4.H1 := by
  intro h1 h2 a hlo
  by_cases hle : a ≤ 301
  · exact h1 a hlo hle
  · exact h2 a (by omega)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R4_H1_R1
