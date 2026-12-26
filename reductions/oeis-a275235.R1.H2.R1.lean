import OMAReductions.R_oeis_a275235_R1

namespace OMA.R_oeis_a275235_R1_H2_R1

/-- Certified extension range: `3000 < n ≤ 4000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 4000 → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2

/-- Remaining open tail: `4000 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a275235_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 4000
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275235_R1_H2_R1
