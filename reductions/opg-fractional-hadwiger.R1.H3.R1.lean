import OMAReductions.R_opg_fractional_hadwiger_R1
import Mathlib

/-!
# Reduction of part (b) of the fractional Hadwiger conjecture

The step `opg-fractional-hadwiger.R1.H3` asks for part (b) of the Reed–Seymour /
Harvey–Wood / Pedersen conjecture: `chi(G) <= hadf(G)` for every finite simple graph
`G`, where `hadf(G)` is the maximum total weight of a bramble whose vertex sets have
total weight at most `1` at every vertex (Harvey–Wood, *Parameters tied to
treewidth*, following Fox and Pedersen; openproblemgarden.org/op/fractional_hadwiger).

The split below routes part (b) through the integer Hadwiger number `had(G)`:

* `H1` is Hadwiger's conjecture (Hadwiger 1943; whole-class statement): every finite
  simple graph satisfies `chi(G) <= had(G)`, i.e. a graph with no `K_t` minor is
  `(t - 1)`-colourable. This is the strongest and most famous hypothesis under
  which the fractional statements are studied.
* `H2` is the easy direction of the fractional relaxation, the inequality
  `had(G) <= hadf(G)`: the branch sets of a largest complete minor are pairwise
  touching connected sets, hence a bramble, and putting weight `1` on each of them
  and `0` elsewhere is a feasible bramble weighting because the branch sets are
  disjoint. This is the standard comparison recorded, for instance, in Harvey–Wood,
  *Parameters tied to treewidth* (arXiv:1601.05844), where the fractional parameter
  is defined as a relaxation of the integer one.

`main` chains the two: `chi(G) <= had(G) <= hadf(G)`. The specific graph is
quantified inside `main`; neither hypothesis mentions it.
-/

namespace OMA.R_opg_fractional_hadwiger_R1_H3_R1

open OMA.S_opg_fractional_hadwiger

/-- Hadwiger's conjecture (1943), whole class: every finite simple graph has
`chi(G) <= had(G)`; equivalently, a graph with no `K_t` minor is `(t - 1)`-colourable. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), chi G ≤ (had G : ℝ)

/-- The easy direction of the fractional relaxation: the integer Hadwiger number is
at most the fractional Hadwiger number, `had(G) <= hadf(G)` (Harvey–Wood,
*Parameters tied to treewidth*: the branch sets of a complete minor form a bramble
with the feasible unit weighting). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), (had G : ℝ) ≤ hadf G

theorem main : H1 → H2 → OMA.R_opg_fractional_hadwiger_R1.H3 := by
  intro h1 h2 V _ _ G
  exact (h1 V G).trans (h2 V G)

end OMA.R_opg_fractional_hadwiger_R1_H3_R1