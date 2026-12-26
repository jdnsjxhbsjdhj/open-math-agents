import OMAReductions.R_oeis_a109411_R1

/-!
Split H1 interval 2 ≤ s at s = 302.
-/

namespace OMA.R_oeis_a109411_R1_H1_R1

open Finset OMA.S_oeis_a109411

def H1 : Prop :=
  ∀ s : ℕ, 2 ≤ s → s ≤ 302 → Even s →
    ¬ IsSemiprime s → ¬ IsSemiprime (2 * s + 1) →
    ¬ (s + 1).Prime → ¬ (2 * s + 3).Prime →
    ∃ p : ℕ, p.Prime ∧ (2 * s + 2 * p - 1).Prime

def H2 : Prop :=
  ∀ s : ℕ, 302 < s → Even s →
    ¬ IsSemiprime s → ¬ IsSemiprime (2 * s + 1) →
    ¬ (s + 1).Prime → ¬ (2 * s + 3).Prime →
    ∃ p : ℕ, p.Prime ∧ (2 * s + 2 * p - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a109411_R1.H1 := by
  intro h1 h2 s hlo
  by_cases hle : s ≤ 302
  · exact h1 s hlo hle
  · exact h2 s (by omega)

end OMA.R_oeis_a109411_R1_H1_R1
