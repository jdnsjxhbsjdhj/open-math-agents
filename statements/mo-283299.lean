import Mathlib

/-!
# Vortex equations with a logarithmic moment map on a flat torus

Source: https://mathoverflow.net/questions/283299
Credit: @Kay0k1

The post asks how the symplectic vortex equations extend to log symplectic targets, and for a correspondence of Hitchin-Kobayashi
type.  main solves the equations completely in the simplest case.

The target is the cylinder M = ℝ × S^1 with the log symplectic form dh/h ∧ dθ, which has a pole along the circle h = 0.  The circle
acts by rotation, and the moment map is log |h|.  The symplectic leaf h > 0 is the punctured plane with coordinate z = h e^(iθ) and
form dr/r ∧ dθ.  main treats maps to this leaf.  The domain is a flat torus ℝ^2 / Λ.  On the plane each bundle is trivial, so a
connection is a pair of functions A1, A2 and a section is a function u with values in the nonzero complex numbers.  Only the
gauge invariant function |u| has to be periodic, so all bundles on the torus are included.  The equations are
  ∂bar_A u = 0,   *F_A + log |u| = τ.

1. (A, u) is a solution if and only if u is parallel for A and |u| is the constant e^τ.
2. Each solution has curvature 0, so it lives on a bundle of degree 0.
3. For each τ there is a solution, so there is no condition of stability on τ.
-/

namespace OMA.S_mo_283299

open Complex

/-- The derivative of a function on the plane in the direction v. -/
noncomputable def pd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ × ℝ) (g : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ g p v

/-- The curvature of the connection d - i (A1 dx + A2 dy). -/
noncomputable def curvature (A1 A2 : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := pd (1, 0) A2 p - pd (0, 1) A1 p

/-- The vortex equations for a section u with values in the punctured plane, with moment map log |u|. -/
def IsLogVortex (τ : ℝ) (A1 A2 : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℂ) : Prop :=
  (∀ p, u p ≠ 0) ∧
  (∀ p, (pd (1, 0) u p - I * A1 p * u p) + I * (pd (0, 1) u p - I * A2 p * u p) = 0) ∧
  (∀ p, curvature A1 A2 p + Real.log ‖u p‖ = τ)

theorem main :
    ∀ (Λ : AddSubgroup (ℝ × ℝ)), (∃ K : Set (ℝ × ℝ), IsCompact K ∧ ∀ p, ∃ l ∈ Λ, p + l ∈ K) → ∀ τ : ℝ,
      (∀ (A1 A2 : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℂ), ContDiff ℝ 1 A1 → ContDiff ℝ 1 A2 → ContDiff ℝ 2 u →
        (∀ l ∈ Λ, ∀ p, ‖u (p + l)‖ = ‖u p‖) →
          (IsLogVortex τ A1 A2 u ↔
            ∀ p, ‖u p‖ = Real.exp τ ∧ pd (1, 0) u p = I * A1 p * u p ∧ pd (0, 1) u p = I * A2 p * u p) ∧
          (IsLogVortex τ A1 A2 u → ∀ p, curvature A1 A2 p = 0)) ∧
      IsLogVortex τ (fun _ => 0) (fun _ => 0) (fun _ => (Real.exp τ : ℂ)) := by
  sorry

end OMA.S_mo_283299
