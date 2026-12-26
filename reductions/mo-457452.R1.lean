import OMAStatements.S_mo_457452

/-! Credit: @bigdegenenergy -/

noncomputable section

open Manifold Set OMA.S_mo_457452
open scoped ContDiff ENNReal Manifold InnerProductSpace

namespace OMA.R_mo_457452_R1

/-- In the even conformal class, a round great circle gives a short bisecting cut.
The round tensor is written as the pullback of the ambient norm squared by the
sphere inclusion. No assumption about attainment is needed in this class.

Mathematical argument: the area density is ρ² with respect to round area, and the
length density is ρ with respect to round arclength. The smooth great circle has
zero surface area, and the antipodal map interchanges the two open hemispheres
and preserves ρ² and round area. Thus the hemisphere areas are both A/2, where
A = ∫ ρ² dσ is positive and finite and σ is round area. Rotate a fixed great
circle using normalized Haar measure on SO(3). For each point of that circle its
rotated image has distribution σ/(4π), by rotation invariance. Fubini therefore
gives mean length 2π ∫ ρ dσ/(4π), at most √(π A) by Cauchy–Schwarz. The length is
continuous on the compact rotation group, so some circle has length no greater
than the mean. Traversing it once gives the cut. Here the intrinsic metric
length of a smooth parametrization is its Riemannian arclength, and normalized
intrinsic two-dimensional Hausdorff measure is Riemannian area. -/
def H1 : Prop :=
  ∀ (g : SmoothMetric) (ρ : Sphere → ℝ),
    ContMDiff (𝓡 2) (𝓘(ℝ)) ∞ ρ → (∀ x, 0 < ρ x) → (∀ x, ρ (-x) = ρ x) →
    (∀ (x : Sphere) (v : TangentSpace (𝓡 2) x),
      g.inner x v v = ρ x ^ 2 *
        (@norm (EuclideanSpace ℝ (Fin 3)) _
          (mfderiv (𝓡 2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (fun y : Sphere ↦ (y : EuclideanSpace ℝ (Fin 3))) x v)) ^ 2) →
    0 < (area g univ).toReal ∧
    ∃ (n : Sphere) (d : Cut),
      d.left = {x : Sphere | 0 < ⟪(x : EuclideanSpace ℝ (Fin 3)),
        (n : EuclideanSpace ℝ (Fin 3))⟫_ℝ} ∧
      d.right = {x : Sphere | ⟪(x : EuclideanSpace ℝ (Fin 3)),
        (n : EuclideanSpace ℝ (Fin 3))⟫_ℝ < 0} ∧
      area g d.left = ENNReal.ofReal ((area g univ).toReal / 2) ∧
      area g d.right = ENNReal.ofReal ((area g univ).toReal / 2) ∧
      length g d ≤ ENNReal.ofReal (Real.sqrt (Real.pi * (area g univ).toReal))

/-- The open remainder: the conditional estimate outside the even conformal class. -/
def H2 : Prop :=
  ∀ (g : SmoothMetric) (c : Cut),
    (¬ ∃ ρ : Sphere → ℝ,
      ContMDiff (𝓡 2) (𝓘(ℝ)) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ x, ρ (-x) = ρ x) ∧
      (∀ (x : Sphere) (v : TangentSpace (𝓡 2) x),
        g.inner x v v = ρ x ^ 2 *
          (@norm (EuclideanSpace ℝ (Fin 3)) _
            (mfderiv (𝓡 2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
              (fun y : Sphere ↦ (y : EuclideanSpace ℝ (Fin 3))) x v)) ^ 2)) →
    ratio g c = cheeger g → area g c.left = area g c.right →
    cheeger g ≤ ENNReal.ofReal (2 * Real.sqrt (Real.pi / (area g univ).toReal))

/-- Dividing the great-circle length bound by the half-area gives the desired
ratio; outside the class we retain both of the original assumptions. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_457452.main := by
  intro h₁ h₂ g c hc hbal
  classical
  by_cases hg : ∃ ρ : Sphere → ℝ,
      ContMDiff (𝓡 2) (𝓘(ℝ)) ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ (∀ x, ρ (-x) = ρ x) ∧
      (∀ (x : Sphere) (v : TangentSpace (𝓡 2) x),
        g.inner x v v = ρ x ^ 2 *
          (@norm (EuclideanSpace ℝ (Fin 3)) _
            (mfderiv (𝓡 2) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
              (fun y : Sphere ↦ (y : EuclideanSpace ℝ (Fin 3))) x v)) ^ 2)
  · obtain ⟨ρ, hs, hp, he, hconf⟩ := hg
    obtain ⟨hA, _n, d, _hl, _hr, hleft, hright, hlen⟩ := h₁ g ρ hs hp he hconf
    have hprod (A : ℝ) (hpos : 0 < A) :
        (2 * Real.sqrt (Real.pi / A)) * (A / 2) = Real.sqrt (Real.pi * A) := by
      rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le]
      calc
        2 * (Real.sqrt Real.pi / Real.sqrt A) * (A / 2) =
            (Real.sqrt Real.pi * A) / Real.sqrt A := by ring
        _ = Real.sqrt Real.pi * Real.sqrt A := by
          apply (div_eq_iff (Real.sqrt_pos.2 hpos).ne').2
          rw [mul_assoc, ← pow_two, Real.sq_sqrt hpos.le]
    refine (iInf_le (ratio g) d).trans ?_
    rw [ratio, hleft, hright, min_self]
    apply ENNReal.div_le_of_le_mul
    rwa [← ENNReal.ofReal_mul (by positivity), hprod _ hA]
  · exact h₂ g c hg hc hbal

end OMA.R_mo_457452_R1
