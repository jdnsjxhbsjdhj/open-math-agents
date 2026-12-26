import OMAReductions.R_oeis_a007497_R1_H1_R1

/-!
Split H1 interval 55 < n at n = 355.
-/

namespace OMA.R_oeis_a007497_R1_H1_R1_H1_R1

open OMA.S_oeis_a007497

def H1 : Prop :=
  ∀ n : ℕ, 55 < n → n ≤ 355 → 2 ∣ a n →
    (1 / 2 : ℝ) * Real.log n < ∏ p ∈ (a n).primeFactors, (1 + (p : ℝ)⁻¹)

def H2 : Prop :=
  ∀ n : ℕ, 355 < n → 2 ∣ a n →
    (1 / 2 : ℝ) * Real.log n < ∏ p ∈ (a n).primeFactors, (1 + (p : ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 355
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a007497_R1_H1_R1_H1_R1
