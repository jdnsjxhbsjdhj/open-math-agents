import OMAReductions.R_oeis_a060003_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a060003_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (Odd n ∧ ¬ _root_.OMA.S_oeis_a060003.Rep n) →
      (n = 1 ∨ n = 3 ∨ n = 17 ∨ n = 137 ∨ n = 227 ∨ n = 977 ∨ n = 1187 ∨ n = 1493 ∨
      n = 5777 ∨ n = 5993)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (Odd n ∧ ¬ _root_.OMA.S_oeis_a060003.Rep n) →
      (n = 1 ∨ n = 3 ∨ n = 17 ∨ n = 137 ∨ n = 227 ∨ n = 977 ∨ n = 1187 ∨ n = 1493 ∨
      n = 5777 ∨ n = 5993)

theorem main : H1 → H2 → OMA.R_oeis_a060003_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a060003_R1_H1_R1
