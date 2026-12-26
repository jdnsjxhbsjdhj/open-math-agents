import Mathlib

/-!
# Explicit curves in the bifurcation locus of quadratic rational maps, in the coordinates of Milnor

Source: https://mathoverflow.net/questions/83274

`X₂` is the closure in `Rat₂` of the set of discontinuity of the map which sends a quadratic rational map to its Julia set, and
`Y₂` is its image in the moduli space `M₂`, which is `ℂ²` by the theorem of Milnor. The question asks what `Y₂` looks like in these
coordinates, for example in a family of cuts.

The coordinates of Milnor are the first two elementary symmetric functions `σ₁, σ₂` of the multipliers of the three fixed points.
`main` gives the coordinates of the polynomials `z^2 + c` and an explicit part of `Y₂` (not all of it):

1. the class of `z^2 + c` has the coordinates `(2, 4 c)`, so the line `σ₁ = 2` is the parameter plane of these
   polynomials, with the parameter `c = σ₂ / 4`;
2. each quadratic rational map `z (z + μ) / (1 + ν z)` with `|μ| = 1`, `|ν| ≤ 1`, `μ ν ≠ 1` is in `X₂`; it has fixed points with the
   multipliers `μ`, `ν` and `τ = (2 - μ - ν) / (1 - μ ν)`, so `Y₂` contains the points `(μ + ν + τ, μ ν + (μ + ν) τ)`, an explicit
   family with three real parameters;
3. in particular the cut by `σ₁ = 2` contains the closed curve `σ₂ = μ (2 - μ)`, `|μ| = 1`, the main cardioid.
-/

namespace OMA.S_mo_83274

open Topology OnePoint

/-- Pairs of polynomials of degree at most 2, given by their coefficients: numerator and denominator. -/
abbrev Coef := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- The numerator. -/
def num (f : Coef) (z : ℂ) : ℂ := f.1 0 + f.1 1 * z + f.1 2 * z ^ 2

/-- The denominator. -/
def den (f : Coef) (z : ℂ) : ℂ := f.2 0 + f.2 1 * z + f.2 2 * z ^ 2

/-- Quadratic rational maps: the resultant of numerator and denominator is not zero. (The space of the question is the
quotient of this open set by scalars; the quotient map is open, and scalars do not change the map.) -/
def Rat₂ : Set Coef :=
  {f | (f.1 2 * f.2 0 - f.1 0 * f.2 2) ^ 2 -
    (f.1 2 * f.2 1 - f.1 1 * f.2 2) * (f.1 1 * f.2 0 - f.1 0 * f.2 1) ≠ 0}

open Classical in
/-- The map of the Riemann sphere given by `f`. -/
noncomputable def toMap (f : Coef) : OnePoint ℂ → OnePoint ℂ
  | OnePoint.infty => if f.2 2 = 0 then ∞ else ((f.1 2 / f.2 2 : ℂ) : OnePoint ℂ)
  | OnePoint.some z => if den f z = 0 then ∞ else ((num f z / den f z : ℂ) : OnePoint ℂ)

/-- The chordal distance on the Riemann sphere. -/
noncomputable def chord : OnePoint ℂ → OnePoint ℂ → ℝ
  | OnePoint.infty, OnePoint.infty => 0
  | OnePoint.infty, OnePoint.some w => 1 / √(1 + ‖w‖ ^ 2)
  | OnePoint.some z, OnePoint.infty => 1 / √(1 + ‖z‖ ^ 2)
  | OnePoint.some z, OnePoint.some w => ‖z - w‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖w‖ ^ 2))

/-- Equicontinuity of the iterates of `F` at `x`. -/
def Equi (F : OnePoint ℂ → OnePoint ℂ) (x : OnePoint ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ n : ℕ, chord (F^[n] x) (F^[n] y) < ε

/-- The Julia set: the complement of the largest open set on which the iterates are equicontinuous. -/
def julia (f : Coef) : Set (OnePoint ℂ) := {x | ∃ U : Set (OnePoint ℂ), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, Equi (toMap f) y}ᶜ

/-- The Hausdorff distance of `A` and `B` is at most `ε` (up to the boundary case). -/
def Close (ε : ℝ) (A B : Set (OnePoint ℂ)) : Prop :=
  (∀ x ∈ A, ∃ y ∈ B, chord x y < ε) ∧ ∀ y ∈ B, ∃ x ∈ A, chord x y < ε

/-- The Julia set depends continuously on the map at `f`. -/
def JCont (f : Coef) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 f, ∀ g ∈ U, g ∈ Rat₂ → Close ε (julia f) (julia g)

/-- The bifurcation locus in `Rat₂`. -/
def X₂ : Set Coef := closure {f | f ∈ Rat₂ ∧ ¬ JCont f} ∩ Rat₂

/-- The multiplier of `f` at a fixed point. -/
noncomputable def mult (f : Coef) : OnePoint ℂ → ℂ
  | OnePoint.infty => f.2 1 / f.1 2
  | OnePoint.some z => deriv (fun w => num f w / den f w) z

/-- The linear factor of a point of the Riemann sphere. -/
def lin : OnePoint ℂ → ℂ → ℂ
  | OnePoint.infty, _ => 1
  | OnePoint.some z, x => x - z

/-- `z 0, z 1, z 2` are the three fixed points of `f`, counted with multiplicity. -/
def IsFix (f : Coef) (z : Fin 3 → OnePoint ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ x : ℂ, num f x - x * den f x = c * (lin (z 0) x * lin (z 1) x * lin (z 2) x)

/-- `p = (σ₁, σ₂)` are the coordinates of Milnor of the class of `f`. -/
def HasCoord (f : Coef) (p : ℂ × ℂ) : Prop :=
  ∃ z : Fin 3 → OnePoint ℂ, IsFix f z ∧ p = (mult f (z 0) + mult f (z 1) + mult f (z 2),
    mult f (z 0) * mult f (z 1) + mult f (z 0) * mult f (z 2) + mult f (z 1) * mult f (z 2))

/-- The bifurcation locus in the coordinates of Milnor. -/
def Y₂ : Set (ℂ × ℂ) := {p | ∃ f ∈ X₂, HasCoord f p}

/-- The polynomial `z^2 + c`. -/
def quad (c : ℂ) : Coef := (![c, 0, 1], ![1, 0, 0])

/-- The rational map `z (z + μ) / (1 + ν z)`. -/
def fam (μ ν : ℂ) : Coef := (![0, μ, 1], ![1, ν, 0])

theorem main :
    (∀ c : ℂ, quad c ∈ Rat₂ ∧ ∀ p, HasCoord (quad c) p ↔ p = (2, 4 * c)) ∧
    (∀ μ ν τ : ℂ, ‖μ‖ = 1 → ‖ν‖ ≤ 1 → μ * ν ≠ 1 → τ * (1 - μ * ν) = 2 - μ - ν →
      fam μ ν ∈ X₂ ∧ HasCoord (fam μ ν) (μ + ν + τ, μ * ν + (μ + ν) * τ) ∧ (μ + ν + τ, μ * ν + (μ + ν) * τ) ∈ Y₂) ∧
    (∀ μ : ℂ, ‖μ‖ = 1 → ((2, μ * (2 - μ)) : ℂ × ℂ) ∈ Y₂) := by
  sorry

end OMA.S_mo_83274
