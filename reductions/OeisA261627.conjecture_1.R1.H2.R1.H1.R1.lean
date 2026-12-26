import OMAReductions.R_OeisA261627_conjecture_1_R1_H2_R1

/-!
Split H1 interval 500000000 < m at m = 500001000.
-/

namespace OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 500000000 < m → m ≤ 500001000 → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m ∧ q + 2 * p = 2 * m + 1

def H2 : Prop :=
  ∀ m : ℕ, 500001000 < m → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      q + r = 4 * m ∧ q + 2 * p = 2 * m + 1

theorem main : H1 → H2 → OMA.R_OeisA261627_conjecture_1_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 500001000
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA261627_conjecture_1_R1_H2_R1_H1_R1
