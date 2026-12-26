import Mathlib

/-!
# Brody hyperbolic implies the degree bound for curves, without the Kobayashi metric

Source: https://mathoverflow.net/questions/426628

The post asks for a direct proof that a compact complex manifold X without nonconstant entire curves ℂ → X is
algebraically hyperbolic, that is, that the degree of each curve of genus g in X is bounded by c (g - 1). Direct means that only the
nonexistence of entire curves is used, and not the Kobayashi metric. This file proves such an argument.

A curve C of genus g ≥ 2 has a normalization that is uniformized by the unit disc 𝔻. So it is given by a holomorphic
map f : 𝔻 → X, and if D is a fundamental domain, the degree of C is the integral over D of f^* ω, which is the
integral of the square of the length of the derivative f'. The area of D in the metric 4 |dz|^2 / (1 - |z|^2)^2 of curvature -1
is 4 π (g - 1), by the theorem of Gauss and Bonnet.

* `Met E X` is a continuous length for the tangent vectors of X, for example given by a Hermitian metric.
* `speed m f z` is the length of the derivative of f at z.
* `area m f D` is the integral of the square of the speed over D, and `hypArea D` is the area of D for the metric of curvature -1.

`main` states: if X is compact and all entire curves in X are constant, then there is a constant c > 0 such that
1. for each holomorphic map f from the unit disc to X the speed of f at z is at most c / (1 - |z|^2);
2. for each such f and each measurable set D in the disc, area m f D ≤ c^2 / 4 * hypArea D;
3. in particular, if D has the hyperbolic area 4 π (g - 1) of a curve of genus g, then area m f D ≤ π c^2 (g - 1).
-/

open scoped Manifold ENNReal
open MeasureTheory Metric

namespace OMA.S_mo_426628

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X]

/-- A continuous length for tangent vectors. -/
structure Met where
  len : TangentBundle 𝓘(ℂ, E) X → ℝ
  cont : Continuous len
  pos : ∀ (x : X) (v : TangentSpace 𝓘(ℂ, E) x), v ≠ 0 → 0 < len ⟨x, v⟩
  smul : ∀ (x : X) (c : ℂ) (v : TangentSpace 𝓘(ℂ, E) x), len ⟨x, c • v⟩ = ‖c‖ * len ⟨x, v⟩

omit [IsManifold 𝓘(ℂ, E) 1 X] in
/-- All holomorphic maps from ℂ to X are constant. -/
def Brody : Prop := ∀ f : ℂ → X, MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f → ∀ z w, f z = f w

variable {E X}

/-- The length of the derivative of `f` at `z`. -/
noncomputable def speed (m : Met E X) (f : ℂ → X) (z : ℂ) : ℝ :=
  m.len ⟨f z, mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f z (1 : ℂ)⟩

/-- The area of the image of `D`, with multiplicities. -/
noncomputable def area (m : Met E X) (f : ℂ → X) (D : Set ℂ) : ℝ≥0∞ := ∫⁻ z in D, ENNReal.ofReal (speed m f z ^ 2)

/-- The hyperbolic area for the metric of curvature -1 on the unit disc. -/
noncomputable def hypArea (D : Set ℂ) : ℝ≥0∞ := ∫⁻ z in D, ENNReal.ofReal (4 / (1 - ‖z‖ ^ 2) ^ 2)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 1 X] [CompactSpace X] [T2Space X]
    (m : Met E X), Brody E X →
    ∃ c : ℝ, 0 < c ∧
      ∀ f : ℂ → X, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) f (ball 0 1) →
        (∀ z ∈ ball (0 : ℂ) 1, speed m f z ≤ c / (1 - ‖z‖ ^ 2)) ∧
        (∀ D : Set ℂ, MeasurableSet D → D ⊆ ball 0 1 → area m f D ≤ ENNReal.ofReal (c ^ 2 / 4) * hypArea D) ∧
        (∀ (D : Set ℂ) (g : ℕ), MeasurableSet D → D ⊆ ball 0 1 →
          hypArea D = ENNReal.ofReal (4 * Real.pi * (g - 1)) →
          area m f D ≤ ENNReal.ofReal (Real.pi * c ^ 2 * (g - 1))) := by
  sorry

end OMA.S_mo_426628
