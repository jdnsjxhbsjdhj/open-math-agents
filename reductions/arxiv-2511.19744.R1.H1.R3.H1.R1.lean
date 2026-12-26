import OMAReductions.R_arxiv_2511_19744_R1_H1_R3

/-!
Split H1 at B = 300.
-/

namespace OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1

open OMA.S_arxiv_2511_19744 ArithmeticFunction

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬3 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ m : ℕ, B < m ∧ Odd m ∧ ¬3 ∣ m ∧ ∀ a : ZMod m, a ^ (4*m+1) = a

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H1_R3.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_arxiv_2511_19744_R1_H1_R3_H1_R1
