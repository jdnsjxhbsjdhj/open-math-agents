import OMAReductions.R_oeis_a238393_R1

/-!
Split H3 interval 1 < n at n = 301.
-/

namespace OMA.R_oeis_a238393_R1_H3_R1

open OMA.S_oeis_a238393

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ∃ k, 0 < k ∧ k < n ∧ (2 * p k * p n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ∃ k, 0 < k ∧ k < n ∧ (2 * p k * p n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a238393_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a238393_R1_H3_R1
