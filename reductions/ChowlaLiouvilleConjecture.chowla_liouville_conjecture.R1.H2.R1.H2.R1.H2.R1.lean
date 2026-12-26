import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1

/-!
Split tail 1 ≤ d at d = 301.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 301 → ∀ H : ℕ, 1 ≤ H → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∑ x ∈ Icc 1 (2 * H * N),
      (∑ r ∈ Ioc H (2 * H), if x ≤ r * N then liouville (x + r * d) else 0) ^ 2) ≤
      2 * (H : ℤ) ^ 2 * N

def H2 : Prop :=
  ∀ d : ℕ, 301 < d → ∀ H : ℕ, 1 ≤ H → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (∑ x ∈ Icc 1 (2 * H * N),
      (∑ r ∈ Ioc H (2 * H), if x ≤ r * N then liouville (x + r * d) else 0) ^ 2) ≤
      2 * (H : ℤ) ^ 2 * N

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 301
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H2_R1
