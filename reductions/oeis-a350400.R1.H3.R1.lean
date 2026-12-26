import OMAReductions.R_oeis_a350400_R1

/-!
Split H3 interval 0 < k at k = 300.
-/

namespace OMA.R_oeis_a350400_R1_H3_R1

open OMA.S_oeis_a350400

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → 1000 < b k →
    ∃ j : ℕ, 0 < j ∧ j ≤ 3*k ∧ b j + 1 = b k

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → 1000 < b k →
    ∃ j : ℕ, 0 < j ∧ j ≤ 3*k ∧ b j + 1 = b k

theorem main : H1 → H2 → OMA.R_oeis_a350400_R1.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a350400_R1_H3_R1
