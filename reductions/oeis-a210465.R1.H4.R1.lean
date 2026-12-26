import OMAReductions.R_oeis_a210465_R1

/-!
Split H4 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a210465_R1_H4_R1

open OMA.S_oeis_a210465

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a210465_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a210465_R1_H4_R1
