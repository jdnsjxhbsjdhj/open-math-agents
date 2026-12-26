import FormalConjectures.ErdosProblems.«87»
import Mathlib

-- Reduction Erdos87.erdos_87.parts.i.R5 of Erdős Problem 87 — i
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- R1 splits the k-chromatic graphs by whether they contain K_k, or failing that K_(k-1); R2
-- discretises ε into integer ratios. This file cuts at a CONSTANT FRACTION of k instead: a
-- graph either contains a clique on at least (1 - ε/2) k vertices or it does not. That is the
-- threshold the arithmetic actually wants, because R(k) grows exponentially - between 2^(k/2)
-- and 4^k - so losing a constant fraction of the clique costs only an exponential factor of the
-- same shape as the (1 - ε)^k the target allows, whereas losing one vertex, as in R1's cut,
-- gains nothing quantitative.

open Filter SimpleGraph

namespace OMA.R_Erdos87_erdos_87_parts_i_R5

/-- **The clique-rich case.** For `0 < ε < 1` and all large `k`, every `k`-chromatic graph that
contains a clique on at least `(1 - ε/2) k` vertices satisfies the bound.

This half is quantitative rather than structural, and it is where the constant-fraction
threshold pays for itself. Graph Ramsey numbers are monotone under containment, so a clique on
`m` vertices inside `G` gives `R(G) ≥ R(m)`, and with `m ≥ (1 - ε/2) k` the exponential bounds
on the diagonal Ramsey numbers - `2^(m/2) ≤ R(m)` from the probabilistic lower bound and
`R(k) ≤ 4^k` from the central binomial coefficient - give
`R(m) ≥ 2^((1 - ε/2) k / 2) ≥ (1 - ε)^k · 4^k ≥ (1 - ε)^k R(k)` once `k` is large, because
`(1 - ε)^k 4^k` decays at rate `4(1 - ε)` per step while `2^((1-ε/2)/2)` is a fixed base above
it for every `ε < 1`. The whole step is therefore a comparison of exponential rates on top of
monotonicity, with no graph theory beyond the containment `K_m ⊑ G`. Note that R1 already
disposes of the extreme case `m = k` by monotonicity alone; the content here is that the same
argument survives shrinking the clique by any constant factor, which is exactly what makes the
complementary case a statement about genuinely clique-poor graphs. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      (∃ m : ℕ, completeGraph (Fin m) ⊑ G ∧ (1 - ε / 2) * (k : ℝ) ≤ (m : ℝ)) →
        (SimpleGraph.diagonalGraphRamsey G : ℝ) >
          (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ)

/-- **The clique-poor case.** The same bound for `k`-chromatic graphs whose largest clique has
fewer than `(1 - ε/2) k` vertices.

This is the whole open content of the problem, and stating it this way says what the difficulty
is: a graph that needs `k` colours while containing no clique of size close to `k` has its
chromatic number forced by global structure rather than by a local obstruction, and the
conjecture asserts that such graphs are still almost as hard to find monochromatically as the
clique itself. The extreme examples are the Kneser graphs and the triangle-free graphs of large
chromatic number, where the clique number is `2` or `3` while `k` is unbounded; there the
first-moment argument on a random two-colouring is favourable, since a sparse `G` has few copies
to begin with, so the expected count of monochromatic copies at `n = (1 - ε)^k R(k)` is small.
What is missing is UNIFORMITY: the first-moment bound depends on the number of vertices and
edges of `G`, and a `k`-chromatic graph may have arbitrarily many of both, so the estimate has
to be driven by `k` alone. A natural route is to pass to a `k`-critical subgraph, where the
minimum degree is at least `k - 1` and the edge count is controlled relative to the vertex
count, and then run the first moment on the critical subgraph using monotonicity of `R` in the
other direction. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      (¬ ∃ m : ℕ, completeGraph (Fin m) ⊑ G ∧ (1 - ε / 2) * (k : ℝ) ≤ (m : ℝ)) →
        (SimpleGraph.diagonalGraphRamsey G : ℝ) >
          (1 - ε) ^ k * (SimpleGraph.diagonalRamsey k : ℝ)

theorem main : H1 → H2 → type_of% @Erdos87.erdos_87.parts.i := by
  intro h1 h2 ε hε hε1
  filter_upwards [h1 ε hε hε1, h2 ε hε hε1] with k hk1 hk2 V _ G hχ
  by_cases hc : ∃ m : ℕ, completeGraph (Fin m) ⊑ G ∧ (1 - ε / 2) * (k : ℝ) ≤ (m : ℝ)
  · exact hk1 V G hχ hc
  · exact hk2 V G hχ hc

end OMA.R_Erdos87_erdos_87_parts_i_R5
