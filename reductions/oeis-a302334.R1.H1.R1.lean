import OMAReductions.R_oeis_a302334_R1

/-!
Split H1 interval 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a302334_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → -2 ≤ (OMA.S_oeis_a302334.a (n + 2) : ℤ) - 2 * (OMA.S_oeis_a302334.a (n + 1) : ℤ) + (OMA.S_oeis_a302334.a n : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → -2 ≤ (OMA.S_oeis_a302334.a (n + 2) : ℤ) - 2 * (OMA.S_oeis_a302334.a (n + 1) : ℤ) + (OMA.S_oeis_a302334.a n : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a302334_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a302334_R1_H1_R1
