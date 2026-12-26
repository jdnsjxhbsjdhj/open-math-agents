import OMAReductions.R_oeis_a230515_R1

/-!
Split H1 interval 16 ≤ n at n = 316.
-/

namespace OMA.R_oeis_a230515_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 316 → Even n →
    ∃ x y z : ℕ, x + y + z = n ∧
      OMA.S_oeis_a230515.IsTerm x ∧
      OMA.S_oeis_a230515.IsTerm y ∧
      OMA.S_oeis_a230515.IsTerm z

def H2 : Prop :=
  ∀ n : ℕ, 316 < n → Even n →
    ∃ x y z : ℕ, x + y + z = n ∧
      OMA.S_oeis_a230515.IsTerm x ∧
      OMA.S_oeis_a230515.IsTerm y ∧
      OMA.S_oeis_a230515.IsTerm z

theorem main : H1 → H2 → OMA.R_oeis_a230515_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 316
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230515_R1_H1_R1
