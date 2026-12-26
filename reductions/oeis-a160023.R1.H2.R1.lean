import OMAReductions.R_oeis_a160023_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a160023_R1_H2_R1

open OMA.S_oeis_a160023

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ p : ℕ, n < p ∧ p.Prime ∧ (p ^ 4 + 7 ^ 4 + 3 ^ 4).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ p : ℕ, n < p ∧ p.Prime ∧ (p ^ 4 + 7 ^ 4 + 3 ^ 4).Prime

theorem main : H1 → H2 → OMA.R_oeis_a160023_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160023_R1_H2_R1
