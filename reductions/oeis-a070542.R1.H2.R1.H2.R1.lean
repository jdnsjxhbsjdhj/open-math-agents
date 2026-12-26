import OMAReductions.R_oeis_a070542_R1_H2_R1

/-!
Split H2 interval 50 ≤ n at n = 350.
-/

namespace OMA.R_oeis_a070542_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n ≤ 350 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < 2 * p ∧ 3 * p ≤ 2 * n ∧ q = 2 * n - p

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n < 2 * p ∧ 3 * p ≤ 2 * n ∧ q = 2 * n - p

theorem main : H1 → H2 → OMA.R_oeis_a070542_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a070542_R1_H2_R1_H2_R1
