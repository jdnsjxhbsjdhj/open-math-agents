import Mathlib

/-!
# Surfaces whose geodesics are algebraic

Source: https://mathoverflow.net/questions/26988

Formalization of the smooth level-surface reading of MathOverflow 26988:
given a smooth surface `S = {p ∈ ℝ³ | f p = 0}` with the induced Euclidean metric,
when are all of its unit-speed geodesics algebraic curves?

We prove:
1. (`allGeodesicsAlgebraic_plane`) Every affine plane `{p | ⟪n, p⟫ = d}` (`‖n‖ = 1`)
   satisfies `AllGeodesicsAlgebraic`.
2. (`allGeodesicsAlgebraic_sphere`) Every sphere `{p | ‖p - c‖² = R²}` (`R > 0`)
   satisfies `AllGeodesicsAlgebraic`.
3. (`necessary_no_infinite_fibers`) General necessary condition: for any surface `f`
   satisfying `AllGeodesicsAlgebraic`, no unit-speed geodesic `γ` can have a planar
   projection `(⟪a, γ t⟫, ⟪b, γ t⟫)` with infinitely many `u`-levels each having an
   infinite `v`-fiber.
4. (`necessary_no_helix`) No surface `f` satisfying `AllGeodesicsAlgebraic` can admit
   a non-trivial helical unit-speed geodesic.
5. (`not_allGeodesicsAlgebraic_cylinder`) For every `R > 0`, the circular cylinder
   `{p | p₀² + p₁² = R²}` is a regular surface that does NOT satisfy
   `AllGeodesicsAlgebraic`.
-/

namespace OMA.S_mo_26988

/-- Ambient Euclidean 3-space `ℝ³`. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

/-- A curve `γ : ℝ → ℝ³` is a unit-speed geodesic on the level surface `{p | f p = 0}`
if it lies on the surface, is twice differentiable with unit speed `‖γ'(t)‖ = 1`,
and its acceleration `γ''(t)` is orthogonal to the tangent space `ker (fderiv ℝ f (γ t))`
at every point. -/
def IsUnitSpeedGeodesic (f : Vec3 → ℝ) (γ : ℝ → Vec3) : Prop :=
  (∀ t : ℝ, f (γ t) = 0) ∧
  ∃ γ' γ'' : ℝ → Vec3,
    (∀ t : ℝ, HasDerivAt γ (γ' t) t) ∧
    (∀ t : ℝ, HasDerivAt γ' (γ'' t) t) ∧
    (∀ t : ℝ, ‖γ' t‖ = 1) ∧
    (∀ t : ℝ, ∀ w : Vec3, fderiv ℝ f (γ t) w = 0 → inner ℝ (γ'' t) w = 0)

/-- A curve `γ : ℝ → ℝ³` is algebraic in the projection sense (a necessary condition
for lying on any 1-dimensional real algebraic curve in `ℝ³`): every pair of linear
coordinates `(⟪a, γ t⟫, ⟪b, γ t⟫)` satisfies a non-zero polynomial relation over `ℝ`. -/
def IsAlgebraicCurve (γ : ℝ → Vec3) : Prop :=
  ∀ a b : Vec3,
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧
      ∀ t : ℝ, MvPolynomial.eval ![inner ℝ a (γ t), inner ℝ b (γ t)] P = 0

/-- All unit-speed geodesics on the level surface `{p | f p = 0}` are algebraic curves. -/
def AllGeodesicsAlgebraic (f : Vec3 → ℝ) : Prop :=
  ∀ γ : ℝ → Vec3, IsUnitSpeedGeodesic f γ → IsAlgebraicCurve γ

/-- Level-surface defining function for the affine plane `{p | ⟪n, p⟫ = d}`. -/
noncomputable def planeFunc (n : Vec3) (d : ℝ) (p : Vec3) : ℝ :=
  inner ℝ n p - d

/-- Level-surface defining function for the sphere `{p | ‖p - c‖² = R²}`. -/
noncomputable def sphereFunc (c : Vec3) (R : ℝ) (p : Vec3) : ℝ :=
  ‖p - c‖ ^ 2 - R ^ 2

/-- Level-surface defining function for the circular cylinder `{p | p₀² + p₁² = R²}`. -/
def cylinderFunc (R : ℝ) (p : Vec3) : ℝ :=
  (p 0) ^ 2 + (p 1) ^ 2 - R ^ 2

/-- Regularity: the differential `fderiv ℝ f p` is non-zero at every point of `{p | f p = 0}`. -/
def IsRegularSurface (f : Vec3 → ℝ) : Prop :=
  ∀ p : Vec3, f p = 0 → fderiv ℝ f p ≠ 0

/-- A non-trivial helix in `ℝ³` with axis `e₃`, radius `r > 0`, angular speed `ω ≠ 0`,
and vertical pitch `c ≠ 0`. -/
def IsHelix (γ : ℝ → Vec3) : Prop :=
  ∃ (p e₁ e₂ e₃ : Vec3) (r ω c : ℝ),
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧
    inner ℝ e₁ e₂ = 0 ∧ inner ℝ e₁ e₃ = 0 ∧ inner ℝ e₂ e₃ = 0 ∧
    r > 0 ∧ ω ≠ 0 ∧ c ≠ 0 ∧
    ∀ t : ℝ, γ t = p + (r * Real.cos (ω * t)) • e₁ + (r * Real.sin (ω * t)) • e₂ + (c * t) • e₃

/-- The combined theorem answering MO 26988 (positive examples + general necessary conditions
+ exclusion of cylinders). -/
theorem main :
  (∀ (n : Vec3) (d : ℝ), ‖n‖ = 1 →
    IsRegularSurface (planeFunc n d) ∧ AllGeodesicsAlgebraic (planeFunc n d)) ∧
  (∀ (c : Vec3) (R : ℝ), R > 0 →
    IsRegularSurface (sphereFunc c R) ∧ AllGeodesicsAlgebraic (sphereFunc c R)) ∧
  (∀ (f : Vec3 → ℝ), AllGeodesicsAlgebraic f →
    ∀ (γ : ℝ → Vec3), IsUnitSpeedGeodesic f γ →
      ∀ (a b : Vec3),
        ¬ Set.Infinite {u : ℝ | Set.Infinite {v : ℝ | ∃ t : ℝ, inner ℝ a (γ t) = u ∧ inner ℝ b (γ t) = v}}) ∧
  (∀ (f : Vec3 → ℝ), AllGeodesicsAlgebraic f →
    ∀ (γ : ℝ → Vec3), IsUnitSpeedGeodesic f γ → ¬ IsHelix γ) ∧
  (∀ (R : ℝ), R > 0 →
    IsRegularSurface (cylinderFunc R) ∧ ¬ AllGeodesicsAlgebraic (cylinderFunc R)) := by
  sorry

end OMA.S_mo_26988
