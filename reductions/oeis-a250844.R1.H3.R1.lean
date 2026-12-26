import OMAReductions.R_oeis_a250844_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a250844_R1_H3_R1

open OMA.S_oeis_a250844

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → a (n + 1) = a n + 42 →
    ∃ y : ℕ, a n = 7 ^ 1 + y ^ 7 ∧ a (n + 1) = 7 ^ 2 + y ^ 7

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → a (n + 1) = a n + 42 →
    ∃ y : ℕ, a n = 7 ^ 1 + y ^ 7 ∧ a (n + 1) = 7 ^ 2 + y ^ 7

theorem main : H1 → H2 → OMA.R_oeis_a250844_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a250844_R1_H3_R1
