import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1

/-!
Split H2 at g = 300.
-/

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1_H2_R1

def H1 : Prop :=
  ∀ g k : ℕ, g ≤ 300 → 0 < g → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    d * Fintype.card V ≤ 2 * G.edgeSet.ncard →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        k * H.verts.ncard ≤ 2 * H.edgeSet.ncard ∧ (g : ℕ∞) < H.coe.egirth

def H2 : Prop :=
  ∀ g k : ℕ, 300 < g → 0 < g → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    d * Fintype.card V ≤ 2 * G.edgeSet.ncard →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        k * H.verts.ncard ≤ 2 * H.edgeSet.ncard ∧ (g : ℕ∞) < H.coe.egirth

theorem main : H1 → H2 → OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H2 := by
  intro h1 h2 g k
  by_cases hle : g ≤ 300
  · exact h1 g k hle
  · exact h2 g k (by omega)

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1_H2_R1
