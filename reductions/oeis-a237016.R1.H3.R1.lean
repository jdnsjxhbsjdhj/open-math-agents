import OMAReductions.R_oeis_a237016_R1

/-!
Split H3 interval 309 < n at n = 609.
-/

namespace OMA.R_oeis_a237016_R1_H3_R1

open ArithmeticFunction
open OMA.S_oeis_a237016

def H1 : Prop :=
  ∀ n : ℕ, 309 < n → n ≤ 609 → ∃ k, 0 < k ∧ 2 * k < n ∧ IsSquare (sigma 1 k * sigma 1 (n - k))

def H2 : Prop :=
  ∀ n : ℕ, 609 < n → ∃ k, 0 < k ∧ 2 * k < n ∧ IsSquare (sigma 1 k * sigma 1 (n - k))

theorem main : H1 → H2 → OMA.R_oeis_a237016_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 609
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237016_R1_H3_R1
