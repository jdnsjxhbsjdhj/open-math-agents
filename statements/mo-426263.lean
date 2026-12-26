import Mathlib

/-!
# The uniformity gap in deforming nonnegative Ricci curvature to positive Ricci curvature

Source: https://mathoverflow.net/questions/426263

Aubin's method spreads positive Ricci curvature by small deformations `g_t` of the metric, and
Ehrlich objects that the uniformity of the estimates is not clear. The point is that a positive
first derivative of the Ricci curvature at every point of a region does not give one `t > 0`
which works on the whole region. The theorem makes this precise for the local convex deformations
`exp (-2 t ψ(x₀)) δ` of the flat metric in dimension `m + 3`, where `ψ` is smooth and vanishes for
`x₀ ≤ 0`. The Ricci tensor is defined from the metric in coordinates, through Christoffel symbols.
-/

namespace OMA.S_mo_426263

/-- Partial derivative in the direction of the `i`th coordinate. -/
noncomputable def pd {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Christoffel symbols `Γ^k_{ij}` of a metric given by its matrix in coordinates. -/
noncomputable def christoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (k i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  1 / 2 * ∑ l, (g x)⁻¹ k l *
    (pd i (fun y => g y j l) x + pd j (fun y => g y i l) x - pd l (fun y => g y i j) x)

/-- The Ricci tensor in coordinates. -/
noncomputable def ricci {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∑ k, pd k (christoffel g k i j) x - ∑ k, pd j (christoffel g k i k) x +
    ∑ k, ∑ l, (christoffel g k k l x * christoffel g l i j x -
      christoffel g k j l x * christoffel g l i k x)

/-- The quadratic form `Ric (v, v)` at `x`. -/
noncomputable def ricciForm {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ricci g i j x * v i * v j

/-- All Ricci curvatures at `x` are positive. -/
def RicciPos {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ricciForm g x v

/-- The deformation `exp (-2 t ψ(x₀)) δ` of the flat metric. -/
noncomputable def deform (m : ℕ) (ψ : ℝ → ℝ) (t : ℝ) (x : Fin (m + 3) → ℝ) :
    Matrix (Fin (m + 3)) (Fin (m + 3)) ℝ :=
  Matrix.diagonal fun _ => Real.exp (2 * (-t * ψ (x 0)))

/-- Smooth functions vanishing on the negative half line. -/
def IsProfile (ψ : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ∀ s ≤ 0, ψ s = 0

/-- One parameter `t₀` works for the whole slab `0 < x₀ < δ`. -/
def UniformOnSlab (m : ℕ) (ψ : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ → ∀ x : Fin (m + 3) → ℝ, 0 < x 0 → x 0 < δ →
    RicciPos (deform m ψ t) x

theorem main :
    ∀ m : ℕ,
      -- the first variation of Ric (v, v)
      (∀ ψ, IsProfile ψ → ∀ x v : Fin (m + 3) → ℝ,
        HasDerivAt (fun t => ricciForm (deform m ψ t) x v)
          (deriv (deriv ψ) (x 0) * ((m + 1) * v 0 ^ 2 + ∑ i, v i ^ 2)) 0) ∧
      -- the exact condition for positivity at time t: a second order term competes
      (∀ ψ, IsProfile ψ → ∀ t > 0, ∀ x : Fin (m + 3) → ℝ,
        RicciPos (deform m ψ t) x ↔
          (m + 1) * t * deriv ψ (x 0) ^ 2 < deriv (deriv ψ) (x 0)) ∧
      -- a uniform parameter exists exactly under a differential inequality
      (∀ ψ, IsProfile ψ → ∀ δ > 0, UniformOnSlab m ψ δ ↔
        ∃ c : ℝ, ∀ s, 0 < s → s < δ →
          0 < deriv (deriv ψ) s ∧ deriv ψ s ^ 2 ≤ c * deriv (deriv ψ) s) ∧
      -- it holds for a suitable profile
      (∃ ψ, IsProfile ψ ∧ ∃ δ > 0, UniformOnSlab m ψ δ) ∧
      -- it fails for another profile although the first variation is positive at all points x₀ > 0
      (∃ ψ, IsProfile ψ ∧ (∀ s > 0, 0 < deriv (deriv ψ) s) ∧
        ∀ t > 0, ∀ δ > 0, ∃ x v : Fin (m + 3) → ℝ, 0 < x 0 ∧ x 0 < δ ∧
          ricciForm (deform m ψ t) x v < 0) := by
  sorry

end OMA.S_mo_426263
