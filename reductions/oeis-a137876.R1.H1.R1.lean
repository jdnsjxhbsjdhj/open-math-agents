import OMAReductions.R_oeis_a137876_R1

/-!
Split H1 interval 7 ≤ m at m = 307.
-/

namespace OMA.R_oeis_a137876_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → m ≤ 307 → m % 3 = 0 →
    ∃ n p q : ℕ, 1 ≤ n ∧ p.Prime ∧ q.Prime ∧ p < 18 * n ∧ 18 * n < q ∧
      q - p = 2 * m ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

def H2 : Prop :=
  ∀ m : ℕ, 307 < m → m % 3 = 0 →
    ∃ n p q : ℕ, 1 ≤ n ∧ p.Prime ∧ q.Prime ∧ p < 18 * n ∧ 18 * n < q ∧
      q - p = 2 * m ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

theorem main : H1 → H2 → OMA.R_oeis_a137876_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 307
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a137876_R1_H1_R1
