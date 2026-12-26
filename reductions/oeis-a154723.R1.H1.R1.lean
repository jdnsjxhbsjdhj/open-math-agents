import OMAReductions.R_oeis_a154723_R1

/-!
Split H1 interval 2001 < n at n = 3001.
-/

namespace OMA.R_oeis_a154723_R1_H1_R1

open OMA.S_oeis_a154723

def H1 : Prop :=
  ∀ n : ℕ, 2001 < n → n ≤ 3001 → n % 3 = 2 →
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 3001 < n → n % 3 = 2 →
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a154723_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3001
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a154723_R1_H1_R1
