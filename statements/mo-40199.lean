import Mathlib

/-!
MathOverflow 40199: Rubber band domains.

Scope: convex sets satisfy the crucial length-monotonicity condition (d).
For a convex set D in a real normed space and a point c of D, the straight
homothety  M(x, t) = (1 - t) x + t c  keeps D invariant, is injective for
t < 1, collapses to the point c at t = 1, and multiplies every distance,
hence the length of every inscribed polygon of a curve, by exactly 1 - t.
Consequently polygonal lengths are non-increasing in t.
Caveat: lengths are measured on finite inscribed polygons (whose supremum is
the length of a rectifiable curve); smoothness of the boundary and the
classification or naming of all such domains are not addressed.
-/

namespace OMA.S_mo_40199

/-- Straight-line homothety towards c. -/
def shrink {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) (t : ℝ) (x : E) : E :=
  (1 - t) • x + t • c

/-- Length of the polygon through the first n + 1 points of a sequence. -/
noncomputable def polyLen {E : Type} [NormedAddCommGroup E] (n : ℕ) (γ : ℕ → E) : ℝ :=
  ∑ i ∈ Finset.range n, dist (γ i) (γ (i + 1))

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (D : Set E) (c : E),
      Convex ℝ D → c ∈ D →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ D, shrink c t x ∈ D) ∧
      (∀ t : ℝ, t < 1 → Function.Injective (shrink c t)) ∧
      (∀ x : E, shrink c 1 x = c) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (n : ℕ) (γ : ℕ → E),
          polyLen n (fun i => shrink c t (γ i)) = (1 - t) * polyLen n γ) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
          ∀ (n : ℕ) (γ : ℕ → E),
          polyLen n (fun i => shrink c t (γ i)) ≤ polyLen n (fun i => shrink c s (γ i))) := by
  sorry

end OMA.S_mo_40199
