import OMAReductions.R_oeis_a066722_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a066722_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (_root_.OMA.S_oeis_a066722.goldbachReps n).card = 6 →
    (n = 60 ∨ n = 66 ∨ n = 72 ∨ n = 100 ∨ n = 106 ∨ n = 110 ∨ n = 116 ∨ n = 118 ∨ n = 134 ∨
      n = 146 ∨ n = 166 ∨ n = 172 ∨ n = 182 ∨ n = 212 ∨ n = 248 ∨ n = 332)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (_root_.OMA.S_oeis_a066722.goldbachReps n).card = 6 →
    (n = 60 ∨ n = 66 ∨ n = 72 ∨ n = 100 ∨ n = 106 ∨ n = 110 ∨ n = 116 ∨ n = 118 ∨ n = 134 ∨
      n = 146 ∨ n = 166 ∨ n = 172 ∨ n = 182 ∨ n = 212 ∨ n = 248 ∨ n = 332)

theorem main : H1 → H2 → OMA.R_oeis_a066722_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a066722_R1_H1_R1
