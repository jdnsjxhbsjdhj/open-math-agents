import Mathlib

/-!
# Quartic link in a 5-sphere

Source: https://mathoverflow.net/questions/323576
Credit: @SirMacke

The source glues `S⁵ = (D² × T³) ∪ (S⁵ ∖ D² × T³)`, with `D²` in the directions `r, w` and `T³` in the directions
`x, y, z`. It takes the three 3-tori `T³_{xyw}, T³_{yzw}, T³_{xzw}` in the complement of `D² × T³` and the 2-torus
`T²_{xy}` in `D² × T³`, and defines
`Q = #(V⁴₍ᵢ₎ ∩ V⁴₍ᵢᵢ₎ ∩ V⁴₍ᵢᵢᵢ₎ ∩ V³)` for Seifert volumes `V` bounded by these four submanifolds.
The proposal is that this is a link invariant and that its value on the four tori is `±1`.

`main` states that proposal: for every such decomposition of `S⁵`, and for every choice of compact connected oriented
Seifert volumes in general position, the signed number of common points is `1` or `-1`. (An invariant of the link
cannot depend on the choice of the Seifert volumes, so the choice is quantified universally.)

Conventions.
* `S⁵` is the unit sphere of `ℝ⁶`, whose coordinates are indexed by `Fin 3 × Fin 2`.
* Angles are real numbers modulo `2π`. The directions `x, y, z` are `0, 1, 2 : Fin 3`; `w` is the angle in `D²`.
* The embedding of `D² × T³` is given on a slightly larger open disc of radius `R > 1`, so that the three 3-tori can be
  pushed off each other, to different radii in `(1, R)`; on `∂D² × T³` itself they would meet.
* The four tori are connected and each volume is connected, so changing an orientation only changes the sign of `Q`.
  The claimed value is `±1`, so no orientation of the tori has to be fixed.
* The question also asks for references. Related: Wan, Wang, Zheng, arXiv:1904.00994, uses the same count, for another
  configuration.
-/

namespace OMA.S_mo_323576

open scoped ContDiff RealInnerProductSpace

/-- Euclidean 6-space. -/
abbrev E6 := EuclideanSpace ℝ (Fin 3 × Fin 2)

/-- The disc directions `r, w`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The 5-sphere. -/
def S5 : Set E6 := Metric.sphere 0 1

/-- `φ (d, θ)` is a smooth embedding in `S⁵` of (the open disc of radius `R > 1`) `× T³`, where `T³ = (ℝ / 2πℤ)³`.
Its restriction to `‖d‖ ≤ 1` is the piece `D² × T³` of the decomposition of `S⁵`. -/
def IsThickenedTorus (R : ℝ) (φ : Plane × (Fin 3 → ℝ) → E6) : Prop :=
  1 < R ∧
  ContDiffOn ℝ ∞ φ (Metric.ball 0 R ×ˢ Set.univ) ∧
  (∀ d ∈ Metric.ball (0 : Plane) R, ∀ θ, φ (d, θ) ∈ S5) ∧
  (∀ d ∈ Metric.ball (0 : Plane) R, ∀ d' ∈ Metric.ball (0 : Plane) R, ∀ θ θ' : Fin 3 → ℝ,
    φ (d, θ) = φ (d', θ') ↔ d = d' ∧ ∀ i, ∃ k : ℤ, θ i - θ' i = 2 * Real.pi * k) ∧
  (∀ d ∈ Metric.ball (0 : Plane) R, ∀ θ, Function.Injective (fderiv ℝ φ (d, θ)))

/-- The 3-torus spanned by the meridian `w` (at radius `ρ`) and the two longitudes other than `a`, at the point `c` of
the circle `a`. For `a = 2, 0, 1` it is `T³_{xyw}`, `T³_{yzw}`, `T³_{xzw}`. -/
def torusW (φ : Plane × (Fin 3 → ℝ) → E6) (ρ : ℝ) (a : Fin 3) (c : ℝ) : Set E6 :=
  {q | ∃ d θ, ‖d‖ = ρ ∧ θ a = c ∧ q = φ (d, θ)}

/-- The 2-torus `T²_{xy}` in the core `{0} × T³` of `D² × T³`, at the point `c` of the circle `z`. -/
def torusU (φ : Plane × (Fin 3 → ℝ) → E6) (c : ℝ) : Set E6 :=
  {q | ∃ θ : Fin 3 → ℝ, θ 2 = c ∧ q = φ (0, θ)}

/-- `V` is a compact connected smooth submanifold with boundary of `ℝ⁶`, of codimension `c`, contained in `S⁵`, and its
boundary is `B`: near each of its points, `V` is `{g = 0, h ≥ 0}` and `B` is `{g = 0, h = 0}`, where `g` has `c`
components, `g` is a submersion along `V`, and `(g, h)` is a submersion along `B`. -/
def IsVolume (c : ℕ) (V B : Set E6) : Prop :=
  IsCompact V ∧ IsConnected V ∧ V ⊆ S5 ∧ B ⊆ V ∧
  ∀ p ∈ V, ∃ (U : Set E6) (g : E6 → Fin c → ℝ) (h : E6 → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ ContDiffOn ℝ ∞ h U ∧
    V ∩ U = {q ∈ U | g q = 0 ∧ 0 ≤ h q} ∧
    B ∩ U = {q ∈ U | g q = 0 ∧ h q = 0} ∧
    (∀ q ∈ V ∩ U, Function.Surjective (fderiv ℝ g q)) ∧
    (∀ q ∈ B ∩ U, Function.Surjective fun v => (fderiv ℝ g q v, fderiv ℝ h q v))

/-- The tangent space of `V` at `p` (the whole tangent space also at a boundary point). -/
def tangent (V : Set E6) (p : E6) : Submodule ℝ E6 := Submodule.span ℝ (tangentConeAt ℝ V p)

/-- `V` is an oriented 4-dimensional Seifert volume of `B` in `S⁵`. As `S⁵` is oriented, an orientation of `V` is the
same as a continuous nowhere zero normal field `n` of `V` in `S⁵`. -/
def IsSeifert4 (V B : Set E6) (n : E6 → E6) : Prop :=
  IsVolume 2 V B ∧ ContinuousOn n V ∧
  ∀ p ∈ V, n p ≠ 0 ∧ ⟪n p, p⟫ = 0 ∧ ∀ v ∈ tangent V p, ⟪n p, v⟫ = 0

/-- `V` is an oriented 3-dimensional Seifert volume of `B` in `S⁵`. The orientation is given by a continuous 3-form `η`
along `V` which vanishes on no tangent space of `V`. -/
def IsSeifert3 (V B : Set E6) (η : E6 → E6 [⋀^Fin 3]→ₗ[ℝ] ℝ) : Prop :=
  IsVolume 3 V B ∧ (∀ t : Fin 3 → E6, ContinuousOn (fun p => η p t) V) ∧
  ∀ p ∈ V, ∀ t : Fin 3 → E6, LinearIndependent ℝ t → (∀ j, t j ∈ tangent V p) → η p t ≠ 0

/-- General position of the four volumes, as needed to count their common points: each common point is interior to all
four, and there the four submanifolds of `S⁵` (of codimensions 1, 1, 1, 2) meet transversely. -/
def InGeneralPosition (V B : Fin 3 → Set E6) (n : Fin 3 → E6 → E6) (VU BU : Set E6) : Prop :=
  ∀ p ∈ (⋂ a, V a) ∩ VU, (∀ a, p ∉ B a) ∧ p ∉ BU ∧
    ∀ v ∈ tangent VU p, (∀ a, ⟪n a p, v⟫ = 0) → v = 0

open Classical in
/-- The sign of a transverse common point `p`: the sign of `det ⟪n a p, t j⟫` for a positively oriented frame `t` of
the tangent space of `VU` at `p` (every such frame gives the same sign). -/
noncomputable def localSign (n : Fin 3 → E6 → E6) (VU : Set E6) (η : E6 → E6 [⋀^Fin 3]→ₗ[ℝ] ℝ) (p : E6) : ℤ :=
  if h : ∃ t : Fin 3 → E6, (∀ j, t j ∈ tangent VU p) ∧ 0 < η p t then
    (SignType.sign (Matrix.det (Matrix.of fun a j => ⟪n a p, h.choose j⟫)) : ℤ)
  else 0

/-- The signed number `#(V 0 ∩ V 1 ∩ V 2 ∩ VU)`. In general position the set is finite. -/
noncomputable def quarticCount (V : Fin 3 → Set E6) (n : Fin 3 → E6 → E6) (VU : Set E6)
    (η : E6 → E6 [⋀^Fin 3]→ₗ[ℝ] ℝ) : ℤ :=
  ∑ᶠ p ∈ (⋂ a, V a) ∩ VU, localSign n VU η p

/-- The proposal: `Q(T³_{xyw}, T³_{yzw}, T³_{xzw}, T²_{xy}) = ±1`, whatever Seifert volumes are used. -/
theorem main :
    ∀ (R : ℝ) (φ : Plane × (Fin 3 → ℝ) → E6), IsThickenedTorus R φ →
    ∀ (ρ : Fin 3 → ℝ), Function.Injective ρ → (∀ a, 1 < ρ a ∧ ρ a < R) →
    ∀ (c : Fin 3 → ℝ) (cU : ℝ)
      (V : Fin 3 → Set E6) (n : Fin 3 → E6 → E6) (VU : Set E6) (η : E6 → E6 [⋀^Fin 3]→ₗ[ℝ] ℝ),
      (∀ a, IsSeifert4 (V a) (torusW φ (ρ a) a (c a)) (n a)) →
      IsSeifert3 VU (torusU φ cU) η →
      InGeneralPosition V (fun a => torusW φ (ρ a) a (c a)) n VU (torusU φ cU) →
      quarticCount V n VU η = 1 ∨ quarticCount V n VU η = -1 := by
  sorry

end OMA.S_mo_323576
