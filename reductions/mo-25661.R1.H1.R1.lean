import OMAReductions.R_mo_25661_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_mo_25661_R1_H1_R1

open OMA.S_mo_25661

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → 4 ≤ m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → r < 1 → k / (m : ℝ) ≠ (r : ℝ)

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → 4 ≤ m → ∀ (k : ℝ), 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) = Real.rpow (m : ℝ) k →
    ∀ r : ℚ, (0 : ℚ) < r → r < 1 → k / (m : ℝ) ≠ (r : ℝ)

theorem main : H1 → H2 → OMA.R_mo_25661_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_mo_25661_R1_H1_R1
