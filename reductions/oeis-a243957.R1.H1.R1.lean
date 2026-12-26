import OMAReductions.R_oeis_a243957_R1

/-!
Split H1 interval 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a243957_R1_H1_R1

open OMA.S_oeis_a243957

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → (f n).Prime → f n % 3 = 1 → ¬ (2 ^ f n - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a243957_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a243957_R1_H1_R1
