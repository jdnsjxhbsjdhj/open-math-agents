import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1

/-!
Split H1 interval 1 ≤ d at d = 301.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 301 → ∀ m : ℕ, 1 ≤ m → ∀ B : ℕ, ∃ H ≥ B, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (m : ℤ) * |∑ r ∈ Ioc H (2 * H), ∑ x ∈ Icc 1 (r * N),
      ((if r ∣ x then (r : ℤ) else 0) - 1) * (liouville x * liouville (x + r * d))| ≤
      (H : ℤ) ^ 2 * N

def H2 : Prop :=
  ∀ d : ℕ, 301 < d → ∀ m : ℕ, 1 ≤ m → ∀ B : ℕ, ∃ H ≥ B, ∃ N₀ : ℕ, ∀ N ≥ N₀,
    (m : ℤ) * |∑ r ∈ Ioc H (2 * H), ∑ x ∈ Icc 1 (r * N),
      ((if r ∣ x then (r : ℤ) else 0) - 1) * (liouville x * liouville (x + r * d))| ≤
      (H : ℤ) ^ 2 * N

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 301
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1_H2_R1_H1_R1
