import OMAReductions.R_oeis_a083754_R1

/-!
Split H1 interval 13 ≤ m at m = 313.
-/

namespace OMA.R_oeis_a083754_R1_H1_R1

open OMA.S_oeis_a083754

def H1 : Prop :=
  ∀ m : ℕ, 13 ≤ m → m ≤ 313 → (m % 10 = 1 ∨ m % 10 = 9) →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a083754.a n = m

def H2 : Prop :=
  ∀ m : ℕ, 313 < m → (m % 10 = 1 ∨ m % 10 = 9) →
    ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a083754.a n = m

theorem main : H1 → H2 → OMA.R_oeis_a083754_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 313
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a083754_R1_H1_R1
