import OMAReductions.R_oeis_a285797_R1

/-!
Split H3 interval 300 < n at n = 600.
-/

namespace OMA.R_oeis_a285797_R1_H3_R1

open OMA.S_oeis_a285797

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 4 = 2 →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ Squarefree u ∧ Squarefree v ∧
      Odd u.primeFactors.card ∧ Odd v.primeFactors.card ∧ n = u + v

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 4 = 2 →
    ∃ u v : ℕ, Odd u ∧ Odd v ∧ Squarefree u ∧ Squarefree v ∧
      Odd u.primeFactors.card ∧ Odd v.primeFactors.card ∧ n = u + v

theorem main : H1 → H2 → OMA.R_oeis_a285797_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a285797_R1_H3_R1
