import Mathlib

/-!
# Fibrewise Fourier transform on nontrivial bundles: X-ray and Radon transforms

Source: https://mathoverflow.net/questions/316358

Second question of the post: are there applications of the fibrewise Fourier transform from functions on
TM to functions on T*M, or other Fourier transforms in geometry over nontrivial vector bundles?

The X-ray transform of a function f on a Euclidean space E is a function on the tangent bundle of the
unit sphere: the oriented line through y with direction u is the point y of the tangent space at u, which
is the orthogonal complement of u. The Radon transform is a function on the tautological line bundle over
the projective space of E, a bundle proved here to have no nowhere zero section. In both cases the
fibrewise Fourier transform of the bundle, applied to the transform of f, is the restriction of the
ordinary Fourier transform of f along the map from the (co)tangent bundle to E. This gives injectivity.
The common source is a slice theorem for the tautological bundle over the space of all subspaces of E.
-/

open MeasureTheory Real FourierTransform

namespace OMA.S_mo_316358

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integration of f over the affine subspaces orthogonal to K, a function on the fibre K. -/
noncomputable def fibreInt (f : E → ℂ) (K : Submodule ℝ E) (x : K) : ℂ :=
  ∫ y : Kᗮ, f ((x : E) + (y : E))

/-- Fourier transform along one fibre K of a bundle, pairing K with its dual by the inner product. -/
noncomputable def fibreFourier (K : Submodule ℝ E) (h : K → ℂ) (ξ : K) : ℂ :=
  ∫ x : K, Complex.exp (-(2 * π * inner ℝ (x : E) (ξ : E) : ℝ) * Complex.I) * h x

/-- The tangent space of the unit sphere at u. -/
noncomputable abbrev tangent (u : E) : Submodule ℝ E := (ℝ ∙ u)ᗮ

/-- X-ray transform: the integral over the line y + t u, with y in the tangent space at u. -/
noncomputable def xray (f : E → ℂ) (u : E) (y : tangent u) : ℂ := ∫ t : ℝ, f ((y : E) + t • u)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E],
    -- slice theorem on the tautological bundle over all subspaces
    (∀ f : E → ℂ, Integrable f → ∀ (K : Submodule ℝ E) (ξ : K),
      fibreFourier K (fibreInt f K) ξ = 𝓕 f (ξ : E)) ∧
    -- tangent bundle of the unit sphere: fibrewise Fourier transform of the X-ray transform
    (∀ f : E → ℂ, Integrable f → ∀ u : E, ‖u‖ = 1 → ∀ ξ : tangent u,
      fibreFourier (tangent u) (xray f u) ξ = 𝓕 f (ξ : E)) ∧
    -- injectivity of the X-ray transform in dimension at least two
    (2 ≤ Module.finrank ℝ E → ∀ f : E → ℂ, Integrable f → Continuous f →
      (∀ u : E, ‖u‖ = 1 → ∀ y : tangent u, xray f u y = 0) → f = 0) ∧
    -- injectivity of the Radon transform, a function on the tautological line bundle
    (1 ≤ Module.finrank ℝ E → ∀ f : E → ℂ, Integrable f → Continuous f →
      (∀ u : E, ‖u‖ = 1 → ∀ x : (ℝ ∙ u), fibreInt f (ℝ ∙ u) x = 0) → f = 0) ∧
    -- that line bundle is nontrivial: a continuous section, seen on the unit sphere, has a zero
    (2 ≤ Module.finrank ℝ E → ∀ s : Metric.sphere (0 : E) 1 → E, Continuous s →
      (∀ u : Metric.sphere (0 : E) 1, s u ∈ (ℝ ∙ (u : E))) →
      (∀ u : Metric.sphere (0 : E) 1, s (-u) = s u) → ∃ u, s u = 0) := by
  sorry

end OMA.S_mo_316358
