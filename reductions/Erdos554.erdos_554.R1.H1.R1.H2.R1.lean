import OMAReductions.R_Erdos554_erdos_554_R1_H1_R1

/-!
Split tail 0 < m at m = 10.
-/

namespace OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1

open Filter SimpleGraph
open scoped Topology

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 10 → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * multicolourGraphRamsey k (cycleGraph 7) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * multicolourGraphRamsey k (cycleGraph 7) ≤ multicolourGraphRamsey k (completeGraph (Fin 3))

theorem main : H1 → H2 → OMA.R_Erdos554_erdos_554_R1_H1_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 10
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_Erdos554_erdos_554_R1_H1_R1_H2_R1
