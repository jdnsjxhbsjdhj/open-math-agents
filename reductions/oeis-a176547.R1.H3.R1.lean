import OMAReductions.R_oeis_a176547_R1

/-!
Split H3 interval 77232917 < p at p = 77233917.
-/

namespace OMA.R_oeis_a176547_R1_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, 77232917 < p → p ≤ 77233917 → p.Prime → p % 36 = 1 → IsSquare (2 * p + 7) →
    ¬ ((6 * p + 1).Prime ∧ ∃ a b : ℕ, 6 * p + 1 = a ^ 2 + 27 * b ^ 2) →
    ¬ LucasLehmerTest p

def H2 : Prop :=
  ∀ p : ℕ, 77233917 < p → p.Prime → p % 36 = 1 → IsSquare (2 * p + 7) →
    ¬ ((6 * p + 1).Prime ∧ ∃ a b : ℕ, 6 * p + 1 = a ^ 2 + 27 * b ^ 2) →
    ¬ LucasLehmerTest p

theorem main : H1 → H2 → OMA.R_oeis_a176547_R1.H3 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 77233917
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a176547_R1_H3_R1
