import OMAReductions.R_mo_251558_R1_H2_R2
import Mathlib

-- Reduction mo-251558.R1.H2.R2.H3.R1 of step mo-251558.R1.H2.R2.H3.
-- Credit: @bigdegenenergy
-- Splits the open core H3 into the closed-set case (Thomassen 1997 / Li-Liu 2024)
-- and the remaining non-closed-set open core.

namespace OMA.R_mo_251558_R1_H2_R2_H3_R1

/-- The closed-set case: some independent set `S` of vertices on `P` has an inner end,
and every inner end has a neighbour outside `P` that has a neighbour in `S`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- The remaining open core: neither subpath component parity, nor a short 2- or 3-vertex reroute,
nor a closed set holds (together with an odd off-path component avoiding `s` and `t`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    let g := P.getVert
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (let B0 := G.deleteEdges {e | e ∈ P.edges}
      ∃ x, ¬ B0.Reachable x s ∧ ¬ B0.Reachable x t ∧
        Odd {y | y ∈ P.support ∧ B0.Reachable x y}.ncard) →
    (¬ ∃ a b, a + 2 ≤ b ∧ b ≤ P.length ∧
      let B := G.deleteEdges ({e | e ∈ P.edges} ∪
        {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ g i) ∧ u ∈ e})
      ∀ x, ¬ B.Reachable x (g a) → ¬ B.Reachable x (g b) →
        Even {y | (∃ i, a < i ∧ i < b ∧ y = g i) ∧ B.Reachable x y}.ncard) →
    (¬ ((∃ a y x z o1 o2, a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧ (y - a) + (z - x) ≤ 3 ∧
        o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (g a) o1 ∧ G.Adj o1 (g x) ∧ G.Adj (g y) o2 ∧ G.Adj o2 (g z)) ∨
      (∃ a y1 x1 y2 x2 z o1 o2 o3, a < y1 ∧ y1 ≤ x1 ∧ x1 < y2 ∧ y2 ≤ x2 ∧ x2 < z ∧
        z ≤ P.length ∧ (y1 - a) + (y2 - x1) + (z - x2) ≤ 5 ∧
        o1 ∉ P.support ∧ o2 ∉ P.support ∧ o3 ∉ P.support ∧
        o1 ≠ o2 ∧ o1 ≠ o3 ∧ o2 ≠ o3 ∧
        G.Adj (g a) o1 ∧ G.Adj o1 (g x1) ∧ G.Adj (g y1) o2 ∧ G.Adj o2 (g x2) ∧
        G.Adj (g y2) o3 ∧ G.Adj o3 (g z)))) →
    (¬ ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ g i ∈ S ∧ g k ∈ S ∧
        g j ∉ S ∧ (g (j - 1) ∈ S ∨ g (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → g i ∈ S → g k ∈ S →
        g j ∉ S → (g (j - 1) ∈ S ∨ g (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (g j) o ∧ ∃ u ∈ S, G.Adj o u)) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

theorem main : H1 → H2 → OMA.R_mo_251558_R1_H2_R2.H3 := by
  intro h1 h2 V _ _ G _ s t P hconn hdeg hP hbip hodd hsp hsr
  by_cases hS : ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧
      (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)
  · exact h1 V G s t P hconn hdeg hP hbip hS
  · exact h2 V G s t P hconn hdeg hP hbip hodd hsp hsr hS

end OMA.R_mo_251558_R1_H2_R2_H3_R1
