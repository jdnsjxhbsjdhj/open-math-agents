import Mathlib

/-!
# The Robin eigenvalue ratio conjecture for convex planar domains

Source: https://arxiv.org/abs/1905.07658
(Richard S. Laugesen, The Robin Laplacian — spectral conjectures, rectangular theorems,
J. Math. Phys. 60 (2019), Conjecture G; see also Yi Gao et al., https://arxiv.org/abs/2612.22316)
Credit: @TurtlesMaster1

Let `Ω ⊂ ℝ²` be a nonempty bounded open convex domain, let `R = √(|Ω| / π)` be the radius of the
open disk `B_R` of the same area as `Ω`, and let `β > 0`. For `D ∈ {Ω, B_R}`, let
`0 < λ₁(D, β) ≤ λ₂(D, β) ≤ ...` be the eigenvalues (with multiplicity) of the Robin Laplacian
associated to the quadratic form `q_{D, β}[u] = ∫_D |∇u|² dx + β ∫_{∂D} u² ds` on `H¹(D)`.

Because every nonempty bounded open convex planar domain `Ω` has a Lipschitz Jordan curve
boundary `∂Ω` of finite perimeter `L > 0` admitting a unit-speed arc-length parametrization
`γ : ℝ → ℝ²` of period `L`, smooth functions `C^∞(ℝ²)` are dense in `H¹(Ω)` with boundary trace
given by restriction `u ∘ γ`. Hence `λ₁(Ω, β)` and `λ₂(Ω, β)` are given exactly by the
Courant-Fischer min-max Rayleigh quotients over `C^∞(ℝ²)`.

Laugesen's Conjecture G asserts that for every nonempty bounded open convex `Ω ⊂ ℝ²` and every
`β > 0`, `λ₂(Ω, β) / λ₁(Ω, β) ≤ λ₂(B_R, β) / λ₁(B_R, β)`, with equality if and only if `Ω` is a
Euclidean disk.
-/

namespace OMA.S_laugesen_robin_eigenvalue_ratio_convex_plane

open MeasureTheory

/-- Planar Euclidean space `ℝ²` equipped with 2D Lebesgue measure `volume`. -/
abbrev R2 := Fin 2 → ℝ

/-- Squared Euclidean norm on `ℝ²`. -/
def euclidNormSq (v : R2) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2

/-- Euclidean norm on `ℝ²`. -/
noncomputable def euclidNorm (v : R2) : ℝ :=
  Real.sqrt (euclidNormSq v)

/-- Open Euclidean disk of center `c` and radius `r` in `ℝ²`. -/
def euclidDisk (c : R2) (r : ℝ) : Set R2 :=
  {x : R2 | euclidNormSq (x - c) < r ^ 2}

/-- `Ω ⊂ ℝ²` is an open Euclidean disk. -/
def IsEuclidDisk (Ω : Set R2) : Prop :=
  ∃ (c : R2) (r : ℝ), 0 < r ∧ Ω = euclidDisk c r

/-- Unit-speed arc-length parametrization `γ` of period `L > 0` for the boundary `frontier Ω`
of a bounded open convex planar domain `Ω`. -/
def IsArcLengthParam (Ω : Set R2) (L : ℝ) (γ : ℝ → R2) : Prop :=
  0 < L ∧
  (∀ s : ℝ, γ (s + L) = γ s) ∧
  Set.InjOn γ (Set.Ico (0 : ℝ) L) ∧
  γ '' Set.Ico (0 : ℝ) L = frontier Ω ∧
  (∀ s1 s2 : ℝ, euclidNorm (γ s1 - γ s2) ≤ |s1 - s2|) ∧
  (∀ᵐ s ∂(volume : Measure ℝ), ∃ v : R2, HasDerivAt γ v s ∧ euclidNormSq v = 1)

/-- Explicit unit-speed arc-length parametrization of the boundary of the disk `euclidDisk 0 R`. -/
noncomputable def diskParam (R : ℝ) (s : ℝ) : R2 :=
  ![R * Real.cos (s / R), R * Real.sin (s / R)]

/-- Radius `R = √(|Ω| / π)` of the open disk having the same 2D area as `Ω`. -/
noncomputable def diskRadius (Ω : Set R2) : ℝ :=
  Real.sqrt ((volume Ω).toReal / Real.pi)

/-- Squared Euclidean gradient `|∇u(x)|²` of a smooth function `u : ℝ² → ℝ`. -/
noncomputable def gradSq (u : R2 → ℝ) (x : R2) : ℝ :=
  (fderiv ℝ u x (Pi.single 0 (1 : ℝ))) ^ 2 + (fderiv ℝ u x (Pi.single 1 (1 : ℝ))) ^ 2

/-- Robin quadratic form `q_{Ω, β}[u] = ∫_Ω |∇u|² dx + β ∫_{∂Ω} u² ds`. -/
noncomputable def robinForm (Ω : Set R2) (L : ℝ) (γ : ℝ → R2) (β : ℝ) (u : R2 → ℝ) : ℝ :=
  (∫ x in Ω, gradSq u x) + β * (∫ s in Set.Ico (0 : ℝ) L, (u (γ s)) ^ 2)

/-- Squared `L²(Ω)` norm `∫_Ω u² dx`. -/
noncomputable def l2Sq (Ω : Set R2) (u : R2 → ℝ) : ℝ :=
  ∫ x in Ω, (u x) ^ 2

/-- First Robin eigenvalue `λ₁(Ω, β)` via the Rayleigh quotient infimum over `C^∞(ℝ²)`. -/
noncomputable def robinLambda1 (Ω : Set R2) (L : ℝ) (γ : ℝ → R2) (β : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u : R2 → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) u ∧ 0 < l2Sq Ω u ∧ r = robinForm Ω L γ β u / l2Sq Ω u}

/-- Maximum Robin Rayleigh quotient on the 2-dimensional span of `u1, u2`. -/
noncomputable def robinRayleighMax2 (Ω : Set R2) (L : ℝ) (γ : ℝ → R2) (β : ℝ)
    (u1 u2 : R2 → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧
    r = robinForm Ω L γ β (fun x => c1 * u1 x + c2 * u2 x) /
      l2Sq Ω (fun x => c1 * u1 x + c2 * u2 x)}

/-- Second Robin eigenvalue `λ₂(Ω, β)` via the Courant-Fischer min-max over 2-dimensional
subspaces of `C^∞(ℝ²)` injecting into `L²(Ω)`. -/
noncomputable def robinLambda2 (Ω : Set R2) (L : ℝ) (γ : ℝ → R2) (β : ℝ) : ℝ :=
  sInf {m : ℝ | ∃ u1 u2 : R2 → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) u1 ∧ ContDiff ℝ (⊤ : ℕ∞) u2 ∧
    (∀ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) → 0 < l2Sq Ω (fun x => c1 * u1 x + c2 * u2 x)) ∧
    m = robinRayleighMax2 Ω L γ β u1 u2}

/-- Laugesen's Robin eigenvalue ratio conjecture (Conjecture G) for convex planar domains:
for every nonempty bounded open convex `Ω ⊂ ℝ²` and every `β > 0`,
`λ₂(Ω, β) / λ₁(Ω, β) ≤ λ₂(B_R, β) / λ₁(B_R, β)`, with equality iff `Ω` is a disk. -/
theorem main :
    ∀ (Ω : Set R2) (L : ℝ) (γ : ℝ → R2) (β : ℝ),
      IsOpen Ω → Ω.Nonempty → Bornology.IsBounded Ω → Convex ℝ Ω →
      IsArcLengthParam Ω L γ →
      0 < β →
      let R := diskRadius Ω
      let ratioΩ := robinLambda2 Ω L γ β / robinLambda1 Ω L γ β
      let ratioB :=
        robinLambda2 (euclidDisk 0 R) (2 * Real.pi * R) (diskParam R) β /
          robinLambda1 (euclidDisk 0 R) (2 * Real.pi * R) (diskParam R) β
      ratioΩ ≤ ratioB ∧ (ratioΩ = ratioB ↔ IsEuclidDisk Ω) := by
  sorry

end OMA.S_laugesen_robin_eigenvalue_ratio_convex_plane
