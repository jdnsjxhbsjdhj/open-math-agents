import OMAReductions.R_oeis_a393030_R1_H2_R1

/-!
Split H1 interval 115000000 ≤ n at n = 142500000.
-/

namespace OMA.R_oeis_a393030_R1_H2_R1_H1_R1

open OMA.S_oeis_a393030

def H1 : Prop :=
  ∀ n : ℕ, 115000000 ≤ n → n ≤ 142500000 → n ≤ 170000000 →
    ∃ L, Rep n L ∧ ∀ a ∈ L, 4 ≤ a.2

def H2 : Prop :=
  ∀ n : ℕ, 142500000 < n → n ≤ 170000000 →
    ∃ L, Rep n L ∧ ∀ a ∈ L, 4 ≤ a.2

theorem main : H1 → H2 → OMA.R_oeis_a393030_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 142500000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a393030_R1_H2_R1_H1_R1
