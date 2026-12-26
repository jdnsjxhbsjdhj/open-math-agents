import Mathlib

/-!
# Can strictly decreasing walks on n points in the plane have almost all n(n-1)/2 possible steps?

For a finite set `S` of `n ≥ 3` distinct points in the Euclidean plane, a *strictly decreasing walk*
of length `k` is a sequence `p 0, p 1, ..., p k` of points of `S` (points may be revisited) with
`p i ≠ p (i + 1)` for every `i < k` and
`dist (p 0) (p 1) > dist (p 1) (p 2) > ... > dist (p (k - 1)) (p k)`.

Let `L(n)` be the maximum length of a strictly decreasing walk over all `n`-point sets
`S ⊂ ℝ²`. Since the step lengths are distinct, no unordered pair of points can be traversed twice,
so `L(n) ≤ n.choose 2`. The question asks whether `L(n) / n.choose 2 → 1` as `n → ∞`.
-/

namespace OMA.S_longest_strictly_decreasing_walk_planar_points

/-- A finite set `S` in the Euclidean plane admits a strictly decreasing walk of length `k`:
a sequence `p 0, ..., p k` in `S` with consecutive points distinct and strictly decreasing
Euclidean step lengths. -/
def IsStrictlyDecreasingWalk (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : Prop :=
  ∃ p : Fin (k + 1) → EuclideanSpace ℝ (Fin 2),
    (∀ i, p i ∈ S) ∧
    (∀ i : Fin k, p i.castSucc ≠ p i.succ) ∧
    StrictAnti (fun i : Fin k => dist (p i.castSucc) (p i.succ))

/-- `L(n)`: the maximum length of a strictly decreasing walk over all sets of `n` distinct points
in the Euclidean plane. -/
noncomputable def maxWalkLength (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = n ∧ IsStrictlyDecreasingWalk S k}

/-- The maximum length `L(n)` of a strictly decreasing walk on `n` points in the Euclidean plane
satisfies `lim_{n → ∞} L(n) / (n choose 2) = 1`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (maxWalkLength n : ℝ) / (n.choose 2 : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_longest_strictly_decreasing_walk_planar_points
