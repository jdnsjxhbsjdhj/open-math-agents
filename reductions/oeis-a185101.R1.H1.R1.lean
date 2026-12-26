import OMAReductions.R_oeis_a185101_R1

/-!
Split H1 interval 4 ≤ m at m = 304.
-/

namespace OMA.R_oeis_a185101_R1_H1_R1

open OMA.S_oeis_a185101

def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m ≤ 304 → m % 2 = 0 →
    ∃ a b : ℕ, a < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      IsNoncomposite a ∧ IsNoncomposite b ∧ (m = a + b ∨ m = 2 + a + b)

def H2 : Prop :=
  ∀ m : ℕ, 304 < m → m % 2 = 0 →
    ∃ a b : ℕ, a < b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧
      IsNoncomposite a ∧ IsNoncomposite b ∧ (m = a + b ∨ m = 2 + a + b)

theorem main : H1 → H2 → OMA.R_oeis_a185101_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 304
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a185101_R1_H1_R1
