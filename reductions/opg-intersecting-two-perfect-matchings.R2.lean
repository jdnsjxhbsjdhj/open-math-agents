import OMAStatements.S_opg_intersecting_two_perfect_matchings
import Mathlib

-- Reduction opg-intersecting-two-perfect-matchings.R2 of "The intersection of two perfect
-- matchings".
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The seam is 3-edge-colourability: a bridgeless cubic graph either has two DISJOINT perfect
-- matchings, in which case the conclusion is immediate, or it is a snark, where the whole
-- difficulty lives. R1 splits differently - existence of one perfect matching (Petersen's
-- theorem) and then completion - so the two reductions are independent.

namespace OMA.R_opg_intersecting_two_perfect_matchings_R2

open OMA.S_opg_intersecting_two_perfect_matchings

/-- **Snarks.** A bridgeless cubic graph with no two disjoint perfect matchings still has two
perfect matchings whose intersection contains no odd edge-cut.

This is the entire content of the problem. A cubic graph has two disjoint perfect matchings
exactly when it is `3`-edge-colourable - the complement of two disjoint perfect matchings in a
cubic graph is a third one - so the graphs excluded here are precisely the snarks, and the
conjecture has been open only for them since it was posed. The structure to exploit is that in
a snark any two perfect matchings must share edges, so one cannot hope for an empty
intersection and must instead control the PARITY of the cuts the intersection contains; since
every edge-cut of a cubic graph separating an odd number of vertices is odd, and bridgelessness
makes every cut have at least three edges, the task is to choose the two matchings so that
their common edges never form a full cut of odd size. The problem sits in the same family as
the Fan-Raspaud conjecture, that every bridgeless cubic graph has three perfect matchings with
empty common intersection, and the Berge-Fulkerson conjecture; a proof of Fan-Raspaud would be
the natural source of the matchings here, and conversely the Petersen graph - the smallest
snark - is the first case to check any construction against. Note that Petersen's theorem
already supplies perfect matchings in abundance, so the difficulty is purely the choice. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ (∃ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
        M₁.edgeSet ∩ M₂.edgeSet = ∅) →
    ∃ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
      ¬ ContainsOddEdgeCut G (M₁.edgeSet ∩ M₂.edgeSet)

/-- **The `3`-edge-colourable case.** A bridgeless cubic graph with two disjoint perfect
matchings satisfies the conclusion.

This half is elementary and should close quickly, but it has to be said: take the two disjoint
matchings, so that their intersection is empty; a subset of the empty set is empty, and the
empty set has cardinality `0`, which is even, so no odd edge-cut is contained in it. The only
care needed is that `ncard` of the empty set really is `0` here and that `Odd 0` is false. The
step is worth isolating precisely because it is free: it shows that every bridgeless cubic
graph outside the snarks is already done, which is what makes the companion step the whole
problem. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    (∃ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
        M₁.edgeSet ∩ M₂.edgeSet = ∅) →
    ∃ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
      ¬ ContainsOddEdgeCut G (M₁.edgeSet ∩ M₂.edgeSet)

theorem main : H1 → H2 → type_of% @OMA.S_opg_intersecting_two_perfect_matchings.main := by
  intro h1 h2 V _ G _ hreg hbr
  by_cases hc : ∃ M₁ M₂ : G.Subgraph, M₁.IsPerfectMatching ∧ M₂.IsPerfectMatching ∧
      M₁.edgeSet ∩ M₂.edgeSet = ∅
  · exact h2 V G hreg hbr hc
  · exact h1 V G hreg hbr hc

end OMA.R_opg_intersecting_two_perfect_matchings_R2
