import OMAReductions.R_oeis_a269363_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_oeis_a269363_R1_H1_R1

open OMA.S_oeis_a269363

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → Odd m → m % 4 = 3 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Odd m → m % 4 = 3 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a269363_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a269363_R1_H1_R1
