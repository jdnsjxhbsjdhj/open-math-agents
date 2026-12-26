import OMAStatements.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

-- Reduction opg-arc-disjoint-directed-cycles-in-regular-directed-graphs.R4 of
-- "Arc-disjoint directed cycles in regular directed graphs".
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R4

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

/-- **Every regular digraph splits into one-factors.** The arcs of a loopless `k`-regular
digraph can be partitioned into `k` permutations of the vertex set, each using only arcs
of the digraph.

This step is a known theorem and is formalisable with what Mathlib already has. Take the
bipartite double cover: one copy of `V` for tails, one for heads, joined when `G` has the
corresponding arc. Regularity makes that bipartite graph `k`-regular, Hall's condition
holds in a regular bipartite graph because any set of tails sends out `k` times its size
in arc-endpoints, so a perfect matching exists, and removing it leaves a
`(k-1)`-regular bipartite graph; induction gives a proper `k`-edge-colouring, i.e. the `k`
permutations. Each permutation is fixed-point-free, since `G` has no loops, so its cycle
decomposition consists of directed cycles of length at least two - which already hands
over `k` arc-disjoint cycles for free, one from each factor. That trivial count is the
baseline the conjecture must beat by a factor of about `(k+1)/2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    ∃ perm : Fin k → V → V,
      (∀ c, Function.Bijective (perm c)) ∧
      (∀ c v, G.Adj v (perm c v)) ∧
      (∀ v w, G.Adj v w → ∃! c : Fin k, perm c v = w)

/-- **Counting the cycles once the factors are in hand.** Given a partition of the arcs
into `k` one-factors, extract `(k+1).choose 2` arc-disjoint directed cycles.

This is the conjecture of Alon, McDiarmid and Molloy (J. Graph Theory 22 (1996) 231-237),
and the one-factorisation is exactly the structure their approach uses: the factors give
`k` cycles immediately, and the whole difficulty is getting `k(k+1)/2`, quadratically
many, out of `k` factors. The bound is sharp, as the complete symmetric digraph on `k+1`
vertices shows: it has `k(k+1)` arcs and every directed cycle consumes at least two, so
`k(k+1)/2` cycles is the most one can hope for, achieved by taking all the digons. That
extremal case is instructive - there every one-factor can be chosen to consist of digons,
so each factor contributes about `(k+1)/2` cycles rather than one, and a proof must show
that a shortage of short cycles in some factor is compensated by rearranging arcs across
factors. The proved bounds are still far away: the original paper gives `5k/2 - 2`
arc-disjoint cycles and, separately, `(3/2^19) k²`; Alon later raised the quadratic
constant to `1/128` for digraphs of minimum out-degree `k`, and Lichiardopol improved the
linear bound to `3d - 4` for minimum out-degree `d ≥ 4`. So the correct order of magnitude
is known and only the constant is missing, which is why isolating the one-factorisation -
a theorem - from the counting is the right division of labour. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ),
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (Finset.univ.filter (fun w => G.Adj w v)).card = k) →
    ∀ perm : Fin k → V → V,
      (∀ c, Function.Bijective (perm c)) →
      (∀ c v, G.Adj v (perm c v)) →
      (∀ v w, G.Adj v w → ∃! c : Fin k, perm c v = w) →
      ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
        (∀ j, IsDirectedCycle G (cyc j)) ∧
        ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → type_of% @OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs.main := by
  intro h1 h2 V _ _ _ G _ k hloop hout hin
  obtain ⟨perm, hbij, hadj, huniq⟩ := h1 V G k hloop hout hin
  exact h2 V G k hloop hout hin perm hbij hadj huniq

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R4
