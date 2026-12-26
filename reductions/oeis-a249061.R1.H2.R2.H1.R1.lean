import OMAReductions.R_oeis_a249061_R1_H2_R2

/-!
Split H1 interval 999 < n at n = 1299.
-/

namespace OMA.R_oeis_a249061_R1_H2_R2_H1_R1

open Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ n : ℕ, 999 < n → n ≤ 1299 → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      δ ≤ ∑ d ∈ Icc 1 t with Odd d, (-(μ d : ℝ) * Real.log d) *
        (((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card : ℝ) / d

def H2 : Prop :=
  ∀ n : ℕ, 1299 < n → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℕ in atTop,
      δ ≤ ∑ d ∈ Icc 1 t with Odd d, (-(μ d : ℝ) * Real.log d) *
        (((range d).filter fun x => x^2 + 8*n ≡ 1 [MOD d]).card : ℝ) / d

theorem main : H1 → H2 → OMA.R_oeis_a249061_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1299
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a249061_R1_H2_R2_H1_R1
