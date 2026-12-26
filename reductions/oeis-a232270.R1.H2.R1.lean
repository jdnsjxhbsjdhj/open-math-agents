import OMAReductions.R_oeis_a232270_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a232270_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → _root_.OMA.S_oeis_a232270.a n = 1 → (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 29 ∨ n = 70 ∨ n = 105)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → _root_.OMA.S_oeis_a232270.a n = 1 → (n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 29 ∨ n = 70 ∨ n = 105)

theorem main : H1 → H2 → OMA.R_oeis_a232270_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a232270_R1_H2_R1
