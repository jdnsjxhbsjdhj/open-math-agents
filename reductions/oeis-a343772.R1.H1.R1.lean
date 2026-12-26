import OMAReductions.R_oeis_a343772_R1

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a343772_R1_H1_R1

open OMA.S_oeis_a343772

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → (n % 4 = 0 ∨ n % 4 = 1) → b n < a n

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → (n % 4 = 0 ∨ n % 4 = 1) → b n < a n

theorem main : H1 → H2 → OMA.R_oeis_a343772_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343772_R1_H1_R1
