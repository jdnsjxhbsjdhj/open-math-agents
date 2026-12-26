import OMAReductions.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1

/-!
Split tail 1 ≤ q at q = 301.
-/

namespace OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ 301 → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    q * (SimpleGraph.classicalRamsey (m + 1) m * SimpleGraph.classicalRamsey k k) ≤
      q * (SimpleGraph.classicalRamsey (k + 1) k * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

def H2 : Prop :=
  ∀ q : ℕ, 301 < q → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
    q * (SimpleGraph.classicalRamsey (m + 1) m * SimpleGraph.classicalRamsey k k) ≤
      q * (SimpleGraph.classicalRamsey (k + 1) k * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 301
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_Erdos1030_erdos_1030_R1_H1_R1_H2_R1_H2_R1
