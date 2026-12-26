import OMAReductions.R_oeis_a335653_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a335653_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n < 1065549 → ∃ p j : ℕ, p.Prime ∧ p ^^^ (2 * n + 1) = 2 ^ j

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n < 1065549 → ∃ p j : ℕ, p.Prime ∧ p ^^^ (2 * n + 1) = 2 ^ j

theorem main : H1 → H2 → OMA.R_oeis_a335653_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a335653_R1_H2_R1
