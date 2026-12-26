import OMAReductions.R_oeis_a365020_R1_H1_R1

/-!
Split tail 250 < k at k = 550.
-/

namespace OMA.R_oeis_a365020_R1_H1_R1_H2_R1

open OMA.S_oeis_a365020

def H1 : Prop :=
  ∀ k : ℕ, 250 < k → k ≤ 550 → IsTerm k

def H2 : Prop :=
  ∀ k : ℕ, 550 < k → IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a365020_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 550
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a365020_R1_H1_R1_H2_R1
