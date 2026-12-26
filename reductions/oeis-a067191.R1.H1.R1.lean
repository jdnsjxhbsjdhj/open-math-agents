import OMAReductions.R_oeis_a067191_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a067191_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (_root_.OMA.S_oeis_a067191.goldbachReps n).card = 5 →
    (n = 48 ∨ n = 54 ∨ n = 64 ∨ n = 70 ∨ n = 74 ∨ n = 76 ∨ n = 82 ∨ n = 86 ∨ n = 94 ∨
      n = 104 ∨ n = 124 ∨ n = 136 ∨ n = 148 ∨ n = 158 ∨ n = 164 ∨ n = 188)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (_root_.OMA.S_oeis_a067191.goldbachReps n).card = 5 →
    (n = 48 ∨ n = 54 ∨ n = 64 ∨ n = 70 ∨ n = 74 ∨ n = 76 ∨ n = 82 ∨ n = 86 ∨ n = 94 ∨
      n = 104 ∨ n = 124 ∨ n = 136 ∨ n = 148 ∨ n = 158 ∨ n = 164 ∨ n = 188)

theorem main : H1 → H2 → OMA.R_oeis_a067191_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a067191_R1_H1_R1
