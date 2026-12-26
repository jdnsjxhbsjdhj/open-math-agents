import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1

/-!
# Step R1.H4 at the correct degree threshold: split off `r ≥ 17`

The docstring of `R_opg_uniquely_hamiltonian_graphs_R1` cites Thomassen (1998) for `r ≥ 300`,
and `H2` of that file already splits off `300 ≤ r`. But the threshold `r < 300` in `H4` is now
badly out of date: the papers below have pushed the bound all the way down to `17`.

* C. Thomassen, *Cycles and matchings in bipartite graphs*, J. Combin. Theory Ser. B 72 (1998)
  104--109: `r ≥ 300`.
* P. Haxell, B. Seamone, J. Verstraete, *Independent dominating sets and Hamiltonian cycles*,
  J. Graph Theory 54 (2007) 233--244, doi 10.1002/jgt.20205: no `r`-regular uniquely Hamiltonian
  graph for `r > 22`.
* H. Liu, X. Liu, B. Ning, *Every `r`-regular Hamiltonian graph with `r ≥ 17` contains a second
  Hamilton cycle*, arXiv:2611.06985 (November 2026): `r ≥ 17`.

So `H1` below (every degree at least `17`, with no upper bound at all) is a *known theorem*,
while the genuinely open part of `H4` is exactly `H2`: the even degrees `6 ≤ r ≤ 16`.
This is a strict improvement of the split already in the parent file, which left 294 open
degrees instead of 6.
-/

namespace OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs

/-- Liu--Liu--Ning (arXiv:2611.06985): every `r`-regular Hamiltonian graph with `r ≥ 17` has a
second Hamilton cycle. Stated for arbitrary `r ≥ 17` (no parity, no upper bound), which is the
form in which they prove it; the parity hypothesis of the parent step is simply discarded. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 17 ≤ r → G.IsRegularOfDegree r →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

/-- The remaining even degrees `6 ≤ r ≤ 16`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), Even r → 6 ≤ r → r ≤ 16 → G.IsRegularOfDegree r →
      ∀ (v : V) (c : G.Walk v v), IsHamiltonCycle G c →
        ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧
          d.edges.toFinset ≠ c.edges.toFinset

theorem main : H1 → H2 → OMA.R_opg_uniquely_hamiltonian_graphs_R1.H4 := by
  intro hlarge hsmall V _ _ G _ r he hr hmax hreg v c hc
  rcases Nat.lt_or_ge r 17 with hlt | hge
  · exact hsmall V G r he hr (by omega) hreg v c hc
  · exact hlarge V G r hge hreg v c hc

end OMA.R_opg_uniquely_hamiltonian_graphs_R1_H4_R2
