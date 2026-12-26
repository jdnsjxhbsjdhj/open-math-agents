import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Range

/-!
# Internal DLA with multiple starting sites
Source: https://mathoverflow.net/questions/235019

This is internal diffusion limited aggregation, in the abelian stack
formulation of Diaconis and Fulton. See also Levine and Peres,
https://arxiv.org/abs/0712.3378, for multiple sources.

Fix every vertex's sequence of destinations before scheduling moves.
The random walk case uses independent uniform neighbor stacks. The
least action principle below is pathwise for arbitrary stacks, even
with loops. It shows that the final sites and the number of moves at
each vertex agree for all terminating legal schedules. Termination
of the random process is taken separately as in the question.
-/

namespace OMA.S_mo_235019

variable {V : Type} [Fintype V] [DecidableEq V]

def arrivals (a : V → ℕ → V) (u : V → ℕ) (v : V) : ℕ :=
  ∑ w : V, ∑ k ∈ Finset.range (u w), if a w k = v then 1 else 0

def stable (h : V → ℕ) (a : V → ℕ → V) (u : V → ℕ) : Prop :=
  ∀ v, h v + arrivals a u v ≤ u v + 1

def legal (h : V → ℕ) (a : V → ℕ → V) (u : V → ℕ) : Prop :=
  ∃ (m : ℕ) (b : ℕ → V → ℕ), b 0 = 0 ∧ b m = u ∧
    ∀ i < m, ∃ v, b i v + 1 < h v + arrivals a (b i) v ∧
      b (i+1) = Function.update (b i) v (b i v + 1)

theorem main : ∀ (h : V → ℕ) (a : V → ℕ → V) (u w : V → ℕ),
    legal h a u → stable h a w →
    u ≤ w ∧ (stable h a u → legal h a w → u = w) := by
  sorry

end OMA.S_mo_235019
