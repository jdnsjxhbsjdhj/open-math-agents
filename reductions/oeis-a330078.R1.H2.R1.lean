import OMAReductions.R_oeis_a330078_R1

namespace OMA.R_oeis_a330078_R1_H2_R1

/-- Prime inputs `n > 20000`, where `n.divisors = {1, n}` gives `H(n) = 1 / (n - 1) < 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n.Prime → OMA.S_oeis_a330078.H n < ((n.divisors.card : ℕ) : ℚ)

/-- Remaining composite inputs `n > 20000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n → ¬ n.Prime → OMA.S_oeis_a330078.H n < ((n.divisors.card : ℕ) : ℚ)

theorem main : H1 → H2 → OMA.R_oeis_a330078_R1.H2 := by
  intro h1 h2 n hn
  by_cases hp : n.Prime
  · exact h1 n hn hp
  · exact h2 n hn hp

end OMA.R_oeis_a330078_R1_H2_R1
