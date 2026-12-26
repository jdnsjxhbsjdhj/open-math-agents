import OMAReductions.R_mo_251558_R1
import Mathlib

-- Reduction mo-251558.R1.H2.R2 of step mo-251558.R1.H2.
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Subpath component parity, short 2- and 3-vertex reroutes, and the open core

This file decomposes `mo-251558.R1.H2` into three cases:

* `H1` is the subpath component parity case: there exists a subpath `P[a..b]` of length at least 2
  such that in `G` restricted to the off-path edges incident to `P[a..b]`, every connected component
  containing neither `P.getVert a` nor `P.getVert b` contains an even number of interior vertices of
  `P[a..b]`. A lollipop argument on `P[a..b]` produces a longer `(P.getVert a, P.getVert b)`-path
  avoiding the rest of `P`, which splices into a longer `(s, t)`-path. This strictly generalizes the
  global parity case `mo-251558.R1.H1`, subsumes adjacent-neighbor reroutes, and settles the 13- and
  16-vertex non-cubic graphs that lack closed sets.
* `H2` is the short 2- or 3-vertex reroute case: either two distinct outside vertices cross along `P`
  with total skipped-gap bound `(y - a) + (z - x) ≤ 3`, or three distinct outside vertices form a
  zigzag along `P` with total gap bound `(y1 - a) + (y2 - x1) + (z - x2) ≤ 5`. Direct path surgery
  yields a strictly longer `(s, t)`-path.
* `H3` is the remaining open core: neither subpath component parity nor a short 2- or 3-vertex
  reroute holds (together with the odd off-path component avoiding `s` and `t`).

`main` is the case distinction.
-/

namespace OMA.R_mo_251558_R1_H2_R2

/-- The subpath component parity case: some subpath `P[a..b]` of length at least 2 has every
component of the off-path bipartite graph restricted to `P[a..b]` that avoids both endpoints
meeting the interior of `P[a..b]` in an even number of vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∃ a b, a + 2 ≤ b ∧ b ≤ P.length ∧
      ∀ x,
        ¬ (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x (P.getVert a) →
        ¬ (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x (P.getVert b) →
        Even {y | (∃ i, a < i ∧ i < b ∧ y = P.getVert i) ∧
          (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x y}.ncard) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- The short 2- or 3-vertex reroute case. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    ((∃ a y x z o1 o2,
        a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧ (y - a) + (z - x) ≤ 3 ∧
        o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x) ∧
        G.Adj (P.getVert y) o2 ∧ G.Adj o2 (P.getVert z)) ∨
      (∃ a y1 x1 y2 x2 z o1 o2 o3,
        a < y1 ∧ y1 ≤ x1 ∧ x1 < y2 ∧ y2 ≤ x2 ∧ x2 < z ∧ z ≤ P.length ∧
        (y1 - a) + (y2 - x1) + (z - x2) ≤ 5 ∧
        o1 ∉ P.support ∧ o2 ∉ P.support ∧ o3 ∉ P.support ∧
        o1 ≠ o2 ∧ o1 ≠ o3 ∧ o2 ≠ o3 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x1) ∧
        G.Adj (P.getVert y1) o2 ∧ G.Adj o2 (P.getVert x2) ∧
        G.Adj (P.getVert y2) o3 ∧ G.Adj o3 (P.getVert z))) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- The remaining open core: neither subpath component parity nor a short 2- or 3-vertex reroute
holds, and some component of `G` minus the edges of `P` avoids `s` and `t` and meets `P` in an odd
number of vertices. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∃ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s ∧
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t ∧
      Odd {y | y ∈ P.support ∧ (G.deleteEdges {e | e ∈ P.edges}).Reachable x y}.ncard) →
    (¬ ∃ a b, a + 2 ≤ b ∧ b ≤ P.length ∧
      ∀ x,
        ¬ (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x (P.getVert a) →
        ¬ (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x (P.getVert b) →
        Even {y | (∃ i, a < i ∧ i < b ∧ y = P.getVert i) ∧
          (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x y}.ncard) →
    (¬ ((∃ a y x z o1 o2,
        a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧ (y - a) + (z - x) ≤ 3 ∧
        o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x) ∧
        G.Adj (P.getVert y) o2 ∧ G.Adj o2 (P.getVert z)) ∨
      (∃ a y1 x1 y2 x2 z o1 o2 o3,
        a < y1 ∧ y1 ≤ x1 ∧ x1 < y2 ∧ y2 ≤ x2 ∧ x2 < z ∧ z ≤ P.length ∧
        (y1 - a) + (y2 - x1) + (z - x2) ≤ 5 ∧
        o1 ∉ P.support ∧ o2 ∉ P.support ∧ o3 ∉ P.support ∧
        o1 ≠ o2 ∧ o1 ≠ o3 ∧ o2 ≠ o3 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x1) ∧
        G.Adj (P.getVert y1) o2 ∧ G.Adj o2 (P.getVert x2) ∧
        G.Adj (P.getVert y2) o3 ∧ G.Adj o3 (P.getVert z)))) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

theorem main : H1 → H2 → H3 → OMA.R_mo_251558_R1.H2 := by
  intro h1 h2 h3 V _ _ G _ s t P hconn hdeg hP hbip hodd
  by_cases hsp : ∃ a b, a + 2 ≤ b ∧ b ≤ P.length ∧
      ∀ x,
        ¬ (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x (P.getVert a) →
        ¬ (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x (P.getVert b) →
        Even {y | (∃ i, a < i ∧ i < b ∧ y = P.getVert i) ∧
          (G.deleteEdges ({e | e ∈ P.edges} ∪
            {e | ∃ u ∈ P.support, (∀ i, a ≤ i → i ≤ b → u ≠ P.getVert i) ∧ u ∈ e})).Reachable
            x y}.ncard
  · exact h1 V G s t P hconn hdeg hP hbip hsp
  · by_cases hsr : (∃ a y x z o1 o2,
        a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧ (y - a) + (z - x) ≤ 3 ∧
        o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x) ∧
        G.Adj (P.getVert y) o2 ∧ G.Adj o2 (P.getVert z)) ∨
      (∃ a y1 x1 y2 x2 z o1 o2 o3,
        a < y1 ∧ y1 ≤ x1 ∧ x1 < y2 ∧ y2 ≤ x2 ∧ x2 < z ∧ z ≤ P.length ∧
        (y1 - a) + (y2 - x1) + (z - x2) ≤ 5 ∧
        o1 ∉ P.support ∧ o2 ∉ P.support ∧ o3 ∉ P.support ∧
        o1 ≠ o2 ∧ o1 ≠ o3 ∧ o2 ≠ o3 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x1) ∧
        G.Adj (P.getVert y1) o2 ∧ G.Adj o2 (P.getVert x2) ∧
        G.Adj (P.getVert y2) o3 ∧ G.Adj o3 (P.getVert z))
    · exact h2 V G s t P hconn hdeg hP hbip hsr
    · exact h3 V G s t P hconn hdeg hP hbip hodd hsp hsr

end OMA.R_mo_251558_R1_H2_R2
