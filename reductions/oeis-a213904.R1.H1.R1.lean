import OMAReductions.R_oeis_a213904_R1

/-!
Split H1 interval 7 ≤ n at n = 307.
-/

namespace OMA.R_oeis_a213904_R1_H1_R1

open OMA.S_oeis_a213904
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 307 → n % 7 ≠ 2 → n % 7 ≠ 5 → ∀ C : ℕ, ∃ X : ℕ, 3 ≤ X ∧
    (C : ℝ) * (1 + (X : ℝ) / Real.log (X : ℝ) ^ 9) <
      (((Finset.range X).filter fun p =>
        5 < p ∧ IsQuad p ∧ IsQuad (p + 30 * n)).card : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → n % 7 ≠ 2 → n % 7 ≠ 5 → ∀ C : ℕ, ∃ X : ℕ, 3 ≤ X ∧
    (C : ℝ) * (1 + (X : ℝ) / Real.log (X : ℝ) ^ 9) <
      (((Finset.range X).filter fun p =>
        5 < p ∧ IsQuad p ∧ IsQuad (p + 30 * n)).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a213904_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a213904_R1_H1_R1
