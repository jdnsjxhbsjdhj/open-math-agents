import OMAReductions.R_mo_381453_R1

/-!
Split H3 interval 7 < x at x = 307.
-/

namespace OMA.R_mo_381453_R1_H3_R1

open OMA.S_mo_381453 ArithmeticFunction Finset

def H1 : Prop :=
  ∀ x : ℕ, 7 < x → x ≤ 307 → ((∑ i ∈ Icc 1 x, M (x/i)^2 : ℤ) : ℝ) < Real.log x.factorial

def H2 : Prop :=
  ∀ x : ℕ, 307 < x → ((∑ i ∈ Icc 1 x, M (x/i)^2 : ℤ) : ℝ) < Real.log x.factorial

theorem main : H1 → H2 → OMA.R_mo_381453_R1.H3 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 307
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_mo_381453_R1_H3_R1
