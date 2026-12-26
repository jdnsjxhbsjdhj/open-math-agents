import OMAReductions.R_oeis_a300139_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a300139_R1_H3_R1

open OMA.S_oeis_a300139

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
          (∃ s : ℤ, 3 * (x : ℤ) - y = 2 * s ^ 2) ∧ (IsSquare (5 * x) ∨ IsSquare y)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
          (∃ s : ℤ, 3 * (x : ℤ) - y = 2 * s ^ 2) ∧ (IsSquare (5 * x) ∨ IsSquare y)

theorem main : H1 → H2 → OMA.R_oeis_a300139_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a300139_R1_H3_R1
