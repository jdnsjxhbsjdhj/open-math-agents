import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1

/-!
Split H2 at l = 300.
-/

namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ l : ℕ, l ≤ 300 → l ∈ ({102, 104, 106, 108, 110, 112, 118} : Finset ℕ) →
    ∃ a b : Fin l → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧
      (∑ j, b j) = 1 + Complex.I ∧
      (∀ i k : Fin l, i ≠ k →
        (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
          b (j + i) * star (b (j + k)))) = -2)

def H2 : Prop :=
  ∀ l : ℕ, 300 < l → l ∈ ({102, 104, 106, 108, 110, 112, 118} : Finset ℕ) →
    ∃ a b : Fin l → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧
      (∑ j, b j) = 1 + Complex.I ∧
      (∀ i k : Fin l, i ≠ k →
        (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
          b (j + i) * star (b (j + k)))) = -2)

theorem main : H1 → H2 → OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 l
  by_cases hle : l ≤ 300
  · exact h1 l hle
  · exact h2 l (by omega)

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H1_R1_H2_R1
