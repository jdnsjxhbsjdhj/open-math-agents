import Mathlib

/-!
# Canonical-Degree Splitting and Hyperbolic Collar Width in `M̄_g`

Source: https://mathoverflow.net/questions/166186 (question body asking for
hyperbolic-metric and flat-metric characterizations of convergence toward a
stable curve in the Deligne–Mumford compactification `M̄_g`).

This statement formalizes two exact quantitative identities underlying
degeneration toward a nodal boundary curve in `M̄_g`:
1. **Hyperbolic collar lemma width:** for every geodesic length `ℓ : ℝ` with
   `0 < ℓ`, define the collar half-width
   `w ℓ := Real.arsinh (1 / Real.sinh (ℓ / 2))`. Then `0 < w ℓ`,
   `Real.sinh (ℓ / 2) * Real.sinh (w ℓ) = 1`, `w` is strictly decreasing on
   `(0, ∞)`, and `Filter.Tendsto w (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop`
   (as a simple closed geodesic pinches to length `0`, its collar expands to
   infinite width, forming a pair of hyperbolic cusps!).
2. **Canonical-degree splitting for abelian differentials:** if a genus-`g`
   curve splits at a separating node into components of genera `g₁, g₂` with
   `g = g₁ + g₂`, then `2 * (g : ℤ) - 2 = (2 * (g₁ : ℤ) - 2) + (2 * (g₂ : ℤ) - 2) + 2`
   (matching the simple-pole residue adjustment at the node: `1 + 1 = 2`).

What is not formalized: the Deligne–Mumford topology on `M̄_g`, Fenchel–Nielsen
coordinates, or convergence of flat structures on translation surfaces.

Credit: @yhay81
-/

namespace OMA.S_mo_166186

theorem main : (let w : ℝ → ℝ := fun ℓ ↦ Real.arsinh (1 / Real.sinh (ℓ / 2)); (∀ ℓ : ℝ, 0 < ℓ → 0 < w ℓ ∧ Real.sinh (ℓ / 2) * Real.sinh (w ℓ) = 1) ∧ (∀ ℓ₁ ℓ₂ : ℝ, 0 < ℓ₁ → ℓ₁ < ℓ₂ → w ℓ₂ < w ℓ₁) ∧ Filter.Tendsto w (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧ (∀ g g₁ g₂ : ℕ, g = g₁ + g₂ → 2 * (g : ℤ) - 2 = (2 * (g₁ : ℤ) - 2) + (2 * (g₂ : ℤ) - 2) + 2) := by sorry

end OMA.S_mo_166186
