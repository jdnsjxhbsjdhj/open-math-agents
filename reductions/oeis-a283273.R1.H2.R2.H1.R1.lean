import OMAReductions.R_oeis_a283273_R1_H2_R2

/-!
Split H1 interval 300 < n at n = 600.
-/

namespace OMA.R_oeis_a283273_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a283273_R1_H2_R2_H1_R1
