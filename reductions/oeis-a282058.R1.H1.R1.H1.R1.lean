import OMAReductions.R_oeis_a282058_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a282058_R1_H1_R1_H1_R1

open OMA.S_oeis_a282058

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → n % 3 ≠ 1 → ¬ IsTri n → n ∉ known → IsTriPlusTwoOddSq n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → n % 3 ≠ 1 → ¬ IsTri n → n ∉ known → IsTriPlusTwoOddSq n

theorem main : H1 → H2 → OMA.R_oeis_a282058_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282058_R1_H1_R1_H1_R1
