import OMAReductions.R_oeis_a355518_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a355518_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (n.Prime ∧ ¬ _root_.OMA.S_oeis_a355518.IsRepresentable n) →
      (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 37 ∨ n = 61 ∨ n = 137)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (n.Prime ∧ ¬ _root_.OMA.S_oeis_a355518.IsRepresentable n) →
      (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 37 ∨ n = 61 ∨ n = 137)

theorem main : H1 → H2 → OMA.R_oeis_a355518_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a355518_R1_H1_R1
