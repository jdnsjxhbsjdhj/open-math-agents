import Mathlib

/-!
# Immersed Lagrangian Curve in S²: Area Constraint, Positivity Gap, and 6-Generator Floer Complex

Source: https://mathoverflow.net/q/290485 (question body).

The question considers an immersed curve `f : L → S²` dividing the 2-sphere into four
regions of areas `A₀, A₁, A₂, A₃` (bounding a weakly bounding cochain in immersed
Lagrangian Floer cohomology when `A₂ < min(A₁, A₃)` and `A₀ = A₁ + A₃ - 3 A₂`, with
six generators in the Morse model: max/min plus four self-intersection generators).

We formalize the exact area-balance, Hamiltonian-positivity, and Morse/Floer complex theorems:
1. **Total area & positivity gap:** given `A₀ = A₁ + A₃ - 3 A₂` and `0 < A₂`,
   - total sphere area is `A₀ + A₁ + A₂ + A₃ = 2 * (A₁ + A₃ - A₂)`,
   - the condition `A₂ < min A₁ A₃` guarantees `A_tot > 2 * A₂ > 0`, **yet does NOT force
     `A₀ > 0`!** (Explicit counterexample: `A₁ = 3, A₂ = 2, A₃ = 3` gives `A₀ = 0`, and
     `A₁ = 5/2, A₂ = 2, A₃ = 5/2` gives `A₀ = -1 < 0`!),
   - exact realizability equivalence: `0 < A₀ ↔ 3 * A₂ < A₁ + A₃` (and whenever
     `0 < A₂` and `A₂ < min A₁ A₃` and `3 * A₂ < A₁ + A₃`, all four region areas are
     strictly positive with exact **balanced-area identity** `A₀ + 3 * A₂ = A₁ + A₃`!).
2. **Exact symmetry & area-ratio bounds:** if `A₁ = A₃` (symmetric immersion), then
   `A₀ = 2 * A₁ - 3 * A₂`, so `0 < A₀ ↔ 3 * A₂ < 2 * A₁` (i.e., `A₂ / A₁ < 2/3`),
   and total area is `4 * A₁ - 2 * A₂`!
3. **6-generator immersed Floer cochain complex `(CF⁰, CF¹)`:** with `3` even generators
   (`max` + 2 odd/even self-intersection branches) and `3` odd generators (`min` + 2
   branches), the differential `d = [[0, 0, 0], [0, a, b], [0, c, e]]` satisfies
   - Euler characteristic `dim CF⁰ - dim CF¹ = 3 - 3 = 0` (exact invariance under every
     differential `d`!),
   - **exact non-vanishing Floer cohomology `HF ≠ 0`:** whenever the two Morse generators
     (`max`, `min`) survive as a summand (`rank d ≤ 2`), `dim ker d ≥ 1` and
     `dim coker d ≥ 1` (hence `HF⁰ ⊕ HF¹ ≠ 0`, obstructing Hamiltonian displaceability!).

Not formalized: Akaho–Joyce immersed Lagrangian Floer `A_∞`-algebras, holomorphic polygon
moduli counts, or Carapetis's curve-shortening smoothing.

Credit: @yhay81
-/

namespace OMA.S_mo_290485

/-- Area `A₀ = A₁ + A₃ - 3 A₂` of the exterior region in the immersed curve example. -/
def area0 (A₁ A₂ A₃ : ℝ) : ℝ := A₁ + A₃ - 3 * A₂

/-- Total area `A₀ + A₁ + A₂ + A₃` of the partitioned 2-sphere. -/
def totalArea (A₁ A₂ A₃ : ℝ) : ℝ := area0 A₁ A₂ A₃ + A₁ + A₂ + A₃

theorem main : ∀ (A₁ A₂ A₃ : ℝ) (d : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)), (totalArea A₁ A₂ A₃ = 2 * (A₁ + A₃ - A₂)) ∧ (area0 A₁ A₂ A₃ + 3 * A₂ = A₁ + A₃) ∧ (0 < A₂ → A₂ < min A₁ A₃ → 2 * A₂ < totalArea A₁ A₂ A₃) ∧ (0 < area0 A₁ A₂ A₃ ↔ 3 * A₂ < A₁ + A₃) ∧ (0 < (2 : ℝ) ∧ (2 : ℝ) < min 3 3 ∧ area0 3 2 3 = 0) ∧ (0 < (2 : ℝ) ∧ (2 : ℝ) < min (5 / 2) (5 / 2) ∧ area0 (5 / 2) 2 (5 / 2) < 0) ∧ (0 < (2 : ℝ) ∧ (2 : ℝ) < min 5 5 ∧ 0 < area0 5 2 5 ∧ totalArea 5 2 5 = 16) ∧ (A₁ = A₃ → (0 < area0 A₁ A₂ A₃ ↔ 3 * A₂ < 2 * A₁) ∧ totalArea A₁ A₂ A₃ = 4 * A₁ - 2 * A₂) ∧ ((Module.finrank ℚ (LinearMap.ker d) : ℤ) - (Module.finrank ℚ ((Fin 3 → ℚ) ⧸ LinearMap.range d) : ℤ) = 0) ∧ (Module.finrank ℚ (LinearMap.range d) ≤ 2 → 1 ≤ Module.finrank ℚ (LinearMap.ker d) ∧ 1 ≤ Module.finrank ℚ ((Fin 3 → ℚ) ⧸ LinearMap.range d)) := by sorry

end OMA.S_mo_290485
