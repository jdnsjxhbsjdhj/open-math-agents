import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card

/-!
# Erdős–Frankl–Rödl near-quadratic lower bound for (18,15)

Source: https://www.renyi.hu/~p_erdos/1986-17.pdf#page=8 (P. Erdős, P. Frankl, V. Rödl,
Graphs and Combinatorics 2 (1986) 113–121, Problem 6.2: the lower bound for `r = 3` and
`e = 15`), as posed on https://lefttosolve.com/p/efr-near-quadratic-18-15
References:
- X. Kong, C. Shangguan, X. Wang, https://arxiv.org/html/2611.05261v2#S1
- C. Shangguan, I. Tamo, https://arxiv.org/abs/1902.05903

Statement: Let `f_3(n, 18, 15)` be the largest number of edges in a `3`-uniform hypergraph on `n`
vertices in which the union of any `15` distinct edges has more than `18` vertices. For every real
`ε > 0`, there exists `n₀` such that `f_3(n, 18, 15) ≥ n ^ (2 - ε)` for every integer `n ≥ n₀`.

Conventions:
- A `3`-uniform hypergraph on `n` vertices is `H : Finset (Finset (Fin n))` such that every edge
  `h ∈ H` has `h.card = 3` (isolated vertices are allowed; edges are distinct since `H` is a
  `Finset`).
- Any `e` distinct edges form a sub-`Finset` `S ⊆ H` with `S.card = e`, and their union is
  `S.biUnion id`. Requiring strictly more than `v` vertices is `v < (S.biUnion id).card`. When
  `H.card < e`, this condition holds vacuously.
- Since `f_3(n, 18, 15)` is the maximum of `H.card` over finitely many qualifying `H` on `Fin n`
  and the empty hypergraph always qualifies, `f_3(n, 18, 15) ≥ (n : ℝ) ^ (2 - ε)` holds if and
  only if there exists a qualifying `H` with `(n : ℝ) ^ (2 - ε) ≤ (H.card : ℝ)`.
- `n₀` and `n` range over `ℕ` (since `n` is the number of vertices), with `n₀ ≤ n`; taking
  `n₀ : ℤ` gives an equivalent statement.

Credit: @xterLeVrai
-/

namespace OMA.S_efr_near_quadratic_18_15

/-- `H` is a `3`-uniform hypergraph on `Fin n` in which the union of any `e` distinct edges has
strictly more than `v` vertices (that is, `H` is `(v, e)`-free). -/
def IsFree {n : ℕ} (v e : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  (∀ h ∈ H, h.card = 3) ∧ ∀ S ⊆ H, S.card = e → v < (S.biUnion id).card

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ H : Finset (Finset (Fin n)), IsFree 18 15 H ∧ (n : ℝ) ^ (2 - ε) ≤ (H.card : ℝ) := by
  sorry

end OMA.S_efr_near_quadratic_18_15
