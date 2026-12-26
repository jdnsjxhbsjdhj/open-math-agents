import OMAReductions.R_oeis_a086552_R1

namespace OMA.R_oeis_a086552_R1_H2_R1

/-- Explicit witnesses `x ∈ {266240, 6300, 6720}` resolving `26 ≤ n ≤ 28`. -/
def H1 : Prop :=
  ∀ n : ℕ, 26 ≤ n → n ≤ 28 →
    ∃ x : ℕ, 2 ≤ x ∧ x.divisors.card = n * (x - 1).divisors.card

/-- Remaining open tail `28 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 < n →
    ∃ x : ℕ, 2 ≤ x ∧ x.divisors.card = n * (x - 1).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a086552_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 28
  · exact h1 n (by omega) hle
  · exact h2 n (by omega)

end OMA.R_oeis_a086552_R1_H2_R1
