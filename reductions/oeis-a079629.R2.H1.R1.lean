import OMAReductions.R_oeis_a079629_R2

/-!
Split H1 interval 1023 < p at p = 2023.
-/

namespace OMA.R_oeis_a079629_R2_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 1023 < p → p ≤ 2023 → p.Prime → (p + 2).Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 2023 < p → p.Prime → (p + 2).Prime → p % 4 = 1 →
    ∃ r : ℕ, r.Prime ∧ (r + 2).Prime ∧ p ^ 2 < r ∧ r + 2 < (p + 2) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a079629_R2.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 2023
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a079629_R2_H1_R1
