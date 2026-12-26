import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1

open OMA.S_opg_mapping_planar_graphs_to_odd_cycles SimpleGraph

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → 1 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth →
    (∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 * k + 1) →
    Nonempty (G →g cycleGraph (2 * k + 1))

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → 1 ≤ k → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsPlanar G → ((4 * k : ℕ) : ℕ∞) ≤ G.egirth →
    (∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = 4 * k + 1) →
    Nonempty (G →g cycleGraph (2 * k + 1))

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H2_R1
