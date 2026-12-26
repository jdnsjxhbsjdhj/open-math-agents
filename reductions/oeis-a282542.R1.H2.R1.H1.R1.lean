import OMAReductions.R_oeis_a282542_R1_H2_R1

/-!
Split H1 interval 16384 < n at n = 17384.
-/

namespace OMA.R_oeis_a282542_R1_H2_R1_H1_R1

open A282542Check

def H1 : Prop :=
  ∀ n : ℕ, 16384 < n → n ≤ 17384 → (∀ d : ℕ, 1 < d → ¬ d^4 ∣ n) → n % 8 = 7 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      x^2+y^2+z^2+w^2 = n ∧ IsSquare (x+3*y+5*z) ∧
      ((∃ t : ℕ, Odd t ∧ y = t^2) ∨ (∃ t : ℕ, Odd t ∧ z = t^2) ∨
        ∃ t : ℕ, Odd t ∧ w = t^2)

def H2 : Prop :=
  ∀ n : ℕ, 17384 < n → (∀ d : ℕ, 1 < d → ¬ d^4 ∣ n) → n % 8 = 7 →
    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧
      x^2+y^2+z^2+w^2 = n ∧ IsSquare (x+3*y+5*z) ∧
      ((∃ t : ℕ, Odd t ∧ y = t^2) ∨ (∃ t : ℕ, Odd t ∧ z = t^2) ∨
        ∃ t : ℕ, Odd t ∧ w = t^2)

theorem main : H1 → H2 → OMA.R_oeis_a282542_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 17384
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282542_R1_H2_R1_H1_R1
