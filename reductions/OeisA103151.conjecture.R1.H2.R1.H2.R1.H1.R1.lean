import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1

open OeisA103151

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ¬ (60 * m + 29).Prime → ¬ (30 * m + 11).Prime →
    (∃ x y : ℕ, x + y = m ∧
      (((30 * x + 11).Prime ∧ (60 * y + 13).Prime) ∨
       ((30 * x + 17).Prime ∧ (60 * y + 1).Prime))) ∨
    (∃ x y : ℕ, x + y + 1 = m ∧
      (((30 * x + 23).Prime ∧ (60 * y + 49).Prime) ∨
       ((30 * x + 29).Prime ∧ (60 * y + 37).Prime)))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ¬ (60 * m + 29).Prime → ¬ (30 * m + 11).Prime →
    (∃ x y : ℕ, x + y = m ∧
      (((30 * x + 11).Prime ∧ (60 * y + 13).Prime) ∨
       ((30 * x + 17).Prime ∧ (60 * y + 1).Prime))) ∨
    (∃ x y : ℕ, x + y + 1 = m ∧
      (((30 * x + 23).Prime ∧ (60 * y + 49).Prime) ∨
       ((30 * x + 29).Prime ∧ (60 * y + 37).Prime)))

theorem main : H1 → H2 → OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA103151_conjecture_R1_H2_R1_H2_R1_H1_R1
