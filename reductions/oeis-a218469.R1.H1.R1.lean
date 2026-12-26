import OMAReductions.R_oeis_a218469_R1

/-!
Split H1 interval 8 ≤ e at e = 308.
-/

namespace OMA.R_oeis_a218469_R1_H1_R1

def H1 : Prop :=
  ∀ e : ℕ, 8 ≤ e → e ≤ 308 → e % 2 = 0 → ¬ (e - 1).Prime → ¬ (e - 3).Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 3 ≤ a ∧ a < b ∧
      (a + b = e ∨ a + b = e - 2)

def H2 : Prop :=
  ∀ e : ℕ, 308 < e → e % 2 = 0 → ¬ (e - 1).Prime → ¬ (e - 3).Prime →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ 3 ≤ a ∧ a < b ∧
      (a + b = e ∨ a + b = e - 2)

theorem main : H1 → H2 → OMA.R_oeis_a218469_R1.H1 := by
  intro h1 h2 e hlo
  by_cases hle : e ≤ 308
  · exact h1 e hlo hle
  · exact h2 e (by omega)

end OMA.R_oeis_a218469_R1_H1_R1
