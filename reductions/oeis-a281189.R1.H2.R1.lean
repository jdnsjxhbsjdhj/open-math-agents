import OMAReductions.R_oeis_a281189_R1

namespace OMA.R_oeis_a281189_R1_H2_R1

/-- Prime parameter tuples `(q, x, k, l)` certified across the first twelve even bases `1 ≤ n ≤ 12`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 12 → ∃ q x k l : ℕ,
    q.Prime ∧ (1 + (2 * n) ^ l * x).Prime ∧
      q < (2 * n) ^ l ∧ x < (2 * n) ^ k ∧ q * x = x + (2 * n) ^ k

/-- Remaining even bases `12 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → ∃ q x k l : ℕ,
    q.Prime ∧ (1 + (2 * n) ^ l * x).Prime ∧
      q < (2 * n) ^ l ∧ x < (2 * n) ^ k ∧ q * x = x + (2 * n) ^ k

theorem main : H1 → H2 → OMA.R_oeis_a281189_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 12
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a281189_R1_H2_R1
