import OMAReductions.R_oeis_a249241_R1

/-!
Split H1 interval 7 ≤ n at n = 53.
-/

namespace OMA.R_oeis_a249241_R1_H1_R1

open OMA.S_oeis_a249241

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 53 → n ≤ 100 →
    (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →
    (a n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 53 < n → n ≤ 100 →
    (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →
    (a n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a249241_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 53
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a249241_R1_H1_R1
