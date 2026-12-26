import Mathlib

/-!
# Bounded isometric immersions of hyperbolic 3-space

Source: https://mathoverflow.net/questions/438028

The question asks for the smallest n such that hyperbolic 3-space embeds isometrically in Euclidean n-space with
bounded image. Hyperbolic 3-space is taken in horospherical coordinates (t, x, y) in R^3, with the metric
dt^2 + e^(2t) (dx^2 + dy^2); the substitution z = e^(-t) gives the upper half space model.

The theorem bounds the smooth version of this number on both sides. No nonempty open piece of hyperbolic 3-space has
a C^3 isometric immersion into R^n for n at most 4, bounded or not. On the other hand there is
an injective smooth isometric immersion of the whole space into R^14 with bounded image.
-/

namespace OMA.S_mo_438028

open scoped ContDiff

/-- The hyperbolic metric at the point p = (t, x, y), in horospherical coordinates. -/
noncomputable def met (p v w : Fin 3 → ℝ) : ℝ :=
  v 0 * w 0 + Real.exp (2 * p 0) * (v 1 * w 1 + v 2 * w 2)

/-- F is isometric on U: it pulls the Euclidean inner product back to the hyperbolic metric. -/
def IsometricOn {n : ℕ} (U : Set (Fin 3 → ℝ)) (F : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p ∈ U, ∀ v w : Fin 3 → ℝ, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) = met p v w

theorem main :
    (∀ (n : ℕ) (U : Set (Fin 3 → ℝ)) (F : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin n)),
      IsOpen U → U.Nonempty → ContDiffOn ℝ 3 F U → IsometricOn U F → 5 ≤ n) ∧
    ∃ F : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 14),
      ContDiff ℝ ∞ F ∧ Function.Injective F ∧ Bornology.IsBounded (Set.range F) ∧
        IsometricOn Set.univ F := by
  sorry

end OMA.S_mo_438028
