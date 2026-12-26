import Mathlib

/-!
# Kakeya sets on surfaces

Source: https://mathoverflow.net/questions/99142 (MathOverflow user Hej, 2012-06-09; CC BY-SA).

Motivated by planar Besicovitch (Kakeya) sets of Lebesgue measure zero, the author defines a Kakeya
set on an open surface equipped with a complete Riemannian metric to be a subset containing a
unit-length geodesic segment in every direction, where two geodesic rays have the same direction if
they remain at finite intrinsic distance from each other, and asks whether a Kakeya set of surface
measure zero can be constructed on every complete open surface.

Conventions:
- Smooth open surfaces are formalized as connected, noncompact two-dimensional `C^∞` submanifolds
  `S ⊆ ℝ³` without boundary carrying the induced Riemannian metric, intrinsic path-length distance
  `surfaceDist S`, Cauchy completeness `IsCompleteSurfaceMetric S`, and two-dimensional Hausdorff
  (surface area) measure `μH[2]`.
- Following the author's clarifications in the comments, directions are equivalence classes of
  unit-speed geodesic rays `γ : [0, ∞) → S` up to finite intrinsic Hausdorff distance
  `SameDirection S γ η` (which is strictly implied by uniform parameter-distance boundedness
  `∃ C ≥ 0, ∀ t ≥ 0, surfaceDist S (γ t) (η t) ≤ C`, and coincides on the Euclidean plane with
  equality of unit direction vectors).
-/

namespace OMA.S_mo_99142

/-- The Euclidean plane `ℝ²`, used as parameter space for surface charts. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Ambient Euclidean three-space `ℝ³`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A connected, noncompact embedded two-dimensional `C^∞` surface without boundary in `ℝ³`. -/
def IsSmoothOpenSurface (S : Set R3) : Prop :=
  S.Nonempty ∧
  IsConnected S ∧
  ¬ IsCompact S ∧
  ∀ p ∈ S, ∃ (U : Set R2) (V : Set R3) (φ : R2 → R3),
    IsOpen U ∧ IsOpen V ∧ p ∈ V ∧
    ContDiff ℝ (⊤ : ℕ∞) φ ∧
    Set.BijOn φ U (S ∩ V) ∧
    ContinuousOn (Function.invFunOn φ U) (S ∩ V) ∧
    ∀ u ∈ U, Function.Injective (fderiv ℝ φ u)

/-- A `C¹` curve `α : [0, 1] → S` joining `p` to `q`. -/
def IsSurfaceCurve (S : Set R3) (p q : R3) (α : ℝ → R3) : Prop :=
  ContDiff ℝ 1 α ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, α t ∈ S) ∧ α 0 = p ∧ α 1 = q

/-- Euclidean (equivalently induced Riemannian) arc length of `α` on `[0, 1]`. -/
noncomputable def curveLength (α : ℝ → R3) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖deriv α t‖

/-- Intrinsic Riemannian distance between `p` and `q` along curves in `S`. -/
noncomputable def surfaceDist (S : Set R3) (p q : R3) : ℝ :=
  sInf (curveLength '' {α : ℝ → R3 | IsSurfaceCurve S p q α})

/-- Completeness of the intrinsic Riemannian distance `surfaceDist S` on `S`. -/
def IsCompleteSurfaceMetric (S : Set R3) : Prop :=
  (∀ p ∈ S, ∀ q ∈ S, ∃ α : ℝ → R3, IsSurfaceCurve S p q α) ∧
  ∀ x : ℕ → R3, (∀ n : ℕ, x n ∈ S) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, surfaceDist S (x m) (x n) < ε) →
    ∃ p ∈ S, Filter.Tendsto (fun n : ℕ => surfaceDist S (x n) p) Filter.atTop (nhds 0)

/-- The geometric tangent plane `T_p S ⊆ ℝ³` of `S` at `p`. -/
def TangentPlane (S : Set R3) (p : R3) : Set R3 :=
  {v : R3 | ∃ γ : ℝ → R3,
    DifferentiableAt ℝ γ 0 ∧ γ 0 = p ∧ (∀ t : ℝ, γ t ∈ S) ∧ deriv γ 0 = v}

/-- A unit-speed Riemannian geodesic ray `γ : [0, ∞) → S`: for all `t > 0`, `‖γ'(t)‖ = 1` and the
ambient acceleration `γ''(t)` is orthogonal to `T_{γ(t)} S` (vanishing covariant acceleration). -/
def IsGeodesicRay (S : Set R3) (γ : ℝ → R3) : Prop :=
  ContinuousOn γ (Set.Ici 0) ∧
  ContDiffOn ℝ 2 γ (Set.Ioi 0) ∧
  (∀ t : ℝ, 0 ≤ t → γ t ∈ S) ∧
  (∀ t : ℝ, 0 < t → ‖deriv γ t‖ = 1) ∧
  ∀ t : ℝ, 0 < t → ∀ v ∈ TangentPlane S (γ t), inner ℝ (deriv (deriv γ) t) v = 0

/-- Two geodesic rays `γ, η : [0, ∞) → S` have the same direction if their images remain within a
uniform finite intrinsic distance `C` of each other. -/
def SameDirection (S : Set R3) (γ η : ℝ → R3) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ t : ℝ, 0 ≤ t → ∃ s : ℝ, 0 ≤ s ∧ surfaceDist S (γ t) (η s) ≤ C) ∧
    (∀ s : ℝ, 0 ≤ s → ∃ t : ℝ, 0 ≤ t ∧ surfaceDist S (γ t) (η s) ≤ C)

/-- A Kakeya set on `S`: a subset `K ⊆ S` containing, for every geodesic ray `γ` on `S`, a
unit-length segment `η([a, a + 1]) ⊆ K` of some geodesic ray `η` having the same direction as
`γ`. -/
def IsKakeyaSet (S K : Set R3) : Prop :=
  K ⊆ S ∧
  ∀ γ : ℝ → R3, IsGeodesicRay S γ →
    ∃ (η : ℝ → R3) (a : ℝ),
      IsGeodesicRay S η ∧ SameDirection S η γ ∧ 0 ≤ a ∧
      ∀ t ∈ Set.Icc a (a + 1), η t ∈ K

theorem main :
    ∀ S : Set R3,
      IsSmoothOpenSurface S →
      IsCompleteSurfaceMetric S →
        ∃ K : Set R3,
          IsKakeyaSet S K ∧
          (MeasureTheory.Measure.hausdorffMeasure 2 : MeasureTheory.Measure R3) K = 0 := by
  sorry

end OMA.S_mo_99142
