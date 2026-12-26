import OMAReductions.R_mo_251558_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-251558.R1.H2.R1.H2.R1.H2.R1 of step mo-251558.R1.H2.R1.H2.R1.H2.
-- Credit: @oceancheol
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Tight second paths on subpaths, and what is left

This is a partial result. It does not prove the step, and mo-251558 stays open.

Let `M` be a subpath of `P` from `a` to `b`, let `B` be a subgraph of `G` that contains `M` and has
no edge at the other vertices of `P`, and let `X` be a set of vertices (only those on `M` matter).
Call `X` a parity set if it does not contain `a` or `b`, contains no two consecutive vertices of
`M`, misses some inner vertex of `M`, and every component of `B` minus the edges of `M` that avoids
`a` and `b` has an even number of vertices of `M` outside `X`. A second path `Q` from `a` to `b` in
`B` is tight if it is as long as `M`, has another support, contains all vertices of `M` outside
`X`, and contains a vertex `o` outside `M` all of whose neighbours in `B` lie on `Q`.

* `H1` is the case in which some `M`, `B` and parity set `X` admit no tight second path. Then `G`
  has a longer path. A Lean proof of `H1` exists and is to be sent as the proof of step
  `mo-251558.R1.H2.R1.H2.R1.H2.R1.H1`.
* `H2` is the rest, and it is open: no closed set, no short reroute, and every `M`, `B` and parity
  set `X` admit a tight second path. We know no instance of `H2` and do not know whether there is
  one. The hypothesis of the step about an odd component is not repeated, because it follows: take
  `M = P`, `B = G` and `X` empty.

What `H1` covers (computer observations, not part of this file). It settles the instance with 16
path vertices described in the reduction `mo-251558.R1.H2.R1.H2.R1`. Proper subpaths are needed: for
the path `0, 1, ..., 24` with eleven outside vertices whose neighbourhoods are `{6, 17, 19}`,
`{3, 12, 18}`, `{1, 14, 24}`, `{7, 9, 23}`, `{15, 22, 24}`, `{6, 11, 13}`, `{0, 16, 21}`,
`{2, 4, 8}`, `{0, 20, 24}`, `{0, 5, 21}`, `{7, 10, 23}`, all hypotheses of the step hold, every `B`
and `X` with `M = P` admit a tight second path, and the subpath from 2 to 24 gives a case of `H1`.
All instances of the step that we sampled (16 to 25 path vertices) are in the case `H1`.

Earlier work. The statement is a path form, with the subpath, the subgraph and the parity set left
free, of Lemma 4.3 of Wu and Zhang (arXiv:2502.10657), which goes back to Thomassen: a longest
path can be exchanged for an equally long one with a chord. The proof of `H1` uses a parity argument
in the style of Thomason (1978) and Thomassen's closed-set method for second Hamiltonian cycles. No
claim of novelty is made for the method. Pull request 354467 by @para1lel, for the step
`mo-251558.R1.H2.R1.H2`, independently uses second paths through a prescribed part of `P` in a
subgraph, and excludes omissions by weights and cuts; that test is not used here.

`main` is the case distinction.
-/

namespace OMA.R_mo_251558_R1_H2_R1_H2_R1_H2_R1

/-- The case in which some subpath `M` of `P`, subgraph `B` and parity set `X` admit no tight
second path. No hypothesis on degrees or connectedness is needed. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s t : V) (P : G.Walk s t),
    P.IsPath → (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    ¬ (∀ (a b : V) (M : G.Walk a b) (B : SimpleGraph V) (X : Finset V), M.IsSubwalk P → B ≤ G →
      (∀ e ∈ M.edges, e ∈ B.edgeSet) → (∀ v ∈ P.support, v ∉ M.support → ∀ w, ¬ B.Adj v w) →
      a ∉ X → b ∉ X → (∀ u v, s(u, v) ∈ M.edges → u ∈ X → v ∉ X) →
      (∃ v ∈ M.support, v ≠ a ∧ v ≠ b ∧ v ∉ X) →
      (∀ y, ¬ (B.deleteEdges {e | e ∈ M.edges}).Reachable y a →
        ¬ (B.deleteEdges {e | e ∈ M.edges}).Reachable y b →
        Even {z | z ∈ M.support ∧ z ∉ X ∧
          (B.deleteEdges {e | e ∈ M.edges}).Reachable y z}.ncard) →
      ∃ Q : B.Walk a b, Q.IsPath ∧ Q.support ≠ M.support ∧ Q.length = M.length ∧
        (∀ v ∈ M.support, v ∉ X → v ∈ Q.support) ∧
        ∃ o ∈ Q.support, o ∉ M.support ∧ ∀ w, B.Adj o w → w ∈ Q.support) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- The remaining case: no closed set, no short reroute, and every subpath `M` of `P`, every
subgraph `B` and every parity set `X` admit a tight second path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (¬ ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)) →
    (¬ ((∃ i o, i < P.length ∧ o ∉ P.support ∧ G.Adj (P.getVert i) o ∧
        G.Adj o (P.getVert (i + 1))) ∨
      (∃ a y x z o1 o2, a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧
        (y - a - 1) + (z - x - 1) ≤ 1 ∧ o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x) ∧
        G.Adj (P.getVert y) o2 ∧ G.Adj o2 (P.getVert z)))) →
    (∀ (a b : V) (M : G.Walk a b) (B : SimpleGraph V) (X : Finset V), M.IsSubwalk P → B ≤ G →
      (∀ e ∈ M.edges, e ∈ B.edgeSet) → (∀ v ∈ P.support, v ∉ M.support → ∀ w, ¬ B.Adj v w) →
      a ∉ X → b ∉ X → (∀ u v, s(u, v) ∈ M.edges → u ∈ X → v ∉ X) →
      (∃ v ∈ M.support, v ≠ a ∧ v ≠ b ∧ v ∉ X) →
      (∀ y, ¬ (B.deleteEdges {e | e ∈ M.edges}).Reachable y a →
        ¬ (B.deleteEdges {e | e ∈ M.edges}).Reachable y b →
        Even {z | z ∈ M.support ∧ z ∉ X ∧
          (B.deleteEdges {e | e ∈ M.edges}).Reachable y z}.ncard) →
      ∃ Q : B.Walk a b, Q.IsPath ∧ Q.support ≠ M.support ∧ Q.length = M.length ∧
        (∀ v ∈ M.support, v ∉ X → v ∈ Q.support) ∧
        ∃ o ∈ Q.support, o ∉ M.support ∧ ∀ w, B.Adj o w → w ∈ Q.support) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

theorem main : H1 → H2 → OMA.R_mo_251558_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ s t P hconn hdeg hP hbip _ hS hR
  by_contra hno
  exact hno (h2 V G s t P hconn hdeg hP hbip hS hR
    (by_contra fun hT => hno (h1 V G s t P hP hbip hT)))

end OMA.R_mo_251558_R1_H2_R1_H2_R1_H2_R1
