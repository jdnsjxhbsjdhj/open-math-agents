import OMAReductions.R_oeis_a271644_R1_H2_R2

/-!
Split H1 interval 10000 < p at p = 11000.
-/

namespace OMA.R_oeis_a271644_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, 10000 < p → p ≤ 11000 → p.Prime → (p % 40 = 31 ∨ p % 40 = 39) →
    ∃ w x y z : ℕ, 0 < w ∧ p = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

def H2 : Prop :=
  ∀ p : ℕ, 11000 < p → p.Prime → (p % 40 = 31 ∨ p % 40 = 39) →
    ∃ w x y z : ℕ, 0 < w ∧ p = w^2 + x^2 + y^2 + z^2 ∧ IsSquare (w*x + 2*x*y + 2*y*z)

theorem main : H1 → H2 → OMA.R_oeis_a271644_R1_H2_R2.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 11000
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a271644_R1_H2_R2_H1_R1
