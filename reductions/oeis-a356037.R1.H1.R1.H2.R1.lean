import OMAReductions.R_oeis_a356037_R1_H1_R1

/-!
Split tail 256 ≤ k at k = 556.
-/

namespace OMA.R_oeis_a356037_R1_H1_R1_H2_R1

open scoped BigOperators Classical

def H1 : Prop :=
  ∀ k : ℕ, 256 ≤ k → k ≤ 556 → ((Finset.range ((k+3).choose 3)).filter fun r =>
      ¬ ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = r).card ≤ k

def H2 : Prop :=
  ∀ k : ℕ, 556 < k → ((Finset.range ((k+3).choose 3)).filter fun r =>
      ¬ ∃ v : Fin 4 → ℕ, ∑ i, (v i).choose 3 = r).card ≤ k

theorem main : H1 → H2 → OMA.R_oeis_a356037_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 556
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a356037_R1_H1_R1_H2_R1
