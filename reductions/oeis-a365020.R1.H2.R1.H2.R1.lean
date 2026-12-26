import OMAReductions.R_oeis_a365020_R1_H2_R1

/-!
Split tail 78 ≤ k at k = 378.
-/

namespace OMA.R_oeis_a365020_R1_H2_R1_H2_R1

open OMA.S_oeis_a365020

def H1 : Prop :=
  ∀ k : ℕ, 78 ≤ k → k ≤ 378 → IsTerm k

def H2 : Prop :=
  ∀ k : ℕ, 378 < k → IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a365020_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 378
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a365020_R1_H2_R1_H2_R1
