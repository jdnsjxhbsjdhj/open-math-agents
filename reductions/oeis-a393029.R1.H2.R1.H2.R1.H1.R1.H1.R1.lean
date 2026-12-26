import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1

/-!
Split H1 interval 234655 < m at m = 500117327.
-/

namespace OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a393029

def H1 : Prop :=
  ∀ m : ℕ, 234655 < m → m ≤ 500117327 → m ≤ 1000000000 →
    ∃ L, Rep m L ∧ ∀ a ∈ L, 3 ≤ a.2

def H2 : Prop :=
  ∀ m : ℕ, 500117327 < m → m ≤ 1000000000 →
    ∃ L, Rep m L ∧ ∀ a ∈ L, 3 ≤ a.2

theorem main : H1 → H2 → OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 500117327
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H1_R1
