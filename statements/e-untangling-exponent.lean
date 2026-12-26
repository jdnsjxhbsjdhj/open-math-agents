import Mathlib

namespace OMA.S_e_untangling_exponent

/-- The closed straight-line segment in `ℝ²` between `a` and `b`. -/
def seg (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)}

/-- A straight-line drawing `q : Fin n → ℝ × ℝ` of a simple graph `G` is plane (crossing-free)
if `q` is injective, no vertex lies on a non-incident edge, and any two distinct edges intersect
only at a common endpoint (and are disjoint if they share no endpoint). -/
def IsPlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (q : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective q ∧
  (∀ u v w : Fin n, G.Adj u v → w ≠ u → w ≠ v → q w ∉ seg (q u) (q v)) ∧
  (∀ u₁ v₁ u₂ v₂ : Fin n, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    ∀ x : ℝ × ℝ, x ∈ seg (q u₁) (q v₁) → x ∈ seg (q u₂) (q v₂) →
      (x = q u₁ ∧ (u₁ = u₂ ∨ u₁ = v₂)) ∨
      (x = q v₁ ∧ (v₁ = u₂ ∨ v₁ = v₂)) ∨
      ({u₁, v₁} : Finset (Fin n)) = {u₂, v₂})

open Classical in
/-- Untangling theorem with exponent `1/2` (beating both the general `n^{1/4}` lower bound and
`n^{0.4948}` upper bound) for all bounded-degree-2 planar graphs (all paths, cycles, matchings,
and disjoint unions thereof): every injective straight-line drawing `p : Fin n → ℝ × ℝ` of any
`n`-vertex graph `G` of maximum degree at most `2` can be untangled into a crossing-free
straight-line drawing `q` keeping at least `√(2n / 3)` vertices fixed. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, (Finset.univ.filter (fun u : Fin n => G.Adj v u)).card ≤ 2) →
      ∀ (p : Fin n → ℝ × ℝ), Function.Injective p →
        ∃ q : Fin n → ℝ × ℝ,
          IsPlaneDrawing G q ∧
          Real.sqrt ((2 * (n : ℝ)) / 3) ≤
            ((Finset.univ.filter (fun v : Fin n => q v = p v)).card : ℝ) := by
  sorry

end OMA.S_e_untangling_exponent
