import OMAReductions.R_oeis_a362018_R1_H2_R1

/-!
Split tail 4815 < k at k = 5815.
-/

namespace OMA.R_oeis_a362018_R1_H2_R1_H2_R1

open OMA.S_oeis_a362018

def H1 : Prop :=
  ∀ k : ℕ, 4815 < k → k ≤ 5815 → ¬ IsTerm k

def H2 : Prop :=
  ∀ k : ℕ, 5815 < k → ¬ IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a362018_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 5815
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a362018_R1_H2_R1_H2_R1
