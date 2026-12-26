import OMAReductions.R_oeis_a130694_R1

/-!
Split tail 10000 < k at k = 11000.
-/

namespace OMA.R_oeis_a130694_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 10000 < k → k ≤ 11000 → OMA.S_oeis_a130694.P k

def H2 : Prop :=
  ∀ k : ℕ, 11000 < k → OMA.S_oeis_a130694.P k

theorem main : H1 → H2 → OMA.R_oeis_a130694_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 11000
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a130694_R1_H2_R1
