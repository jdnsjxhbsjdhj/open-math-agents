import Mathlib

/-!
# The Dual Pair `U(1) × U(1)`: Hermitian/Skew-Hermitian Isometries and Norm-`1` Torus

Source: https://mathoverflow.net/questions/178209 (question body on the theta
lifting dual pair `(U(V), U(W))` for `1`-dimensional Hermitian and
skew-Hermitian spaces `V, W` over a quadratic extension `E / F`).

For any field `E` with a ring involution `σ : E →+* E` (`∀ x, σ (σ x) = x`),
nonzero `a ∈ E` with `σ a = a` (Hermitian), and nonzero `b ∈ E` with
`σ b = -b` (skew-Hermitian), this statement formalizes:
1. **Isometry group equality:** `u : E` preserves `H(x, y) = a * x * σ y` iff
   `u * σ u = 1`, and preserves `S(x, y) = b * x * σ y` iff `u * σ u = 1`
   (both equal the same abelian norm-`1` torus `U(1)`).
2. **Product form is skew-Hermitian:** `σ (a * b) = -(a * b)` (making `V ⊗ W`
   a `1`-dimensional skew-Hermitian/symplectic space for the dual pair).
3. **Subgroup closure and Hilbert 90 parametrization:** `{u : E | u * σ u = 1}`
   contains `1` and is closed under multiplication and inversion, and for every
   `t : E` with `t ≠ 0`, `t * (σ t)⁻¹` lies in `U(1)`.

What is not formalized: global theta lifts, Weil representations over adele
rings `𝔸_E`, or the nonvanishing criterion for `Θ(χ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_178209

theorem main : ∀ (E : Type) [Field E] (σ : E →+* E) (a b : E), (∀ x : E, σ (σ x) = x) → a ≠ 0 → σ a = a → b ≠ 0 → σ b = -b → (∀ u : E, (∀ x y : E, a * (u * x) * σ (u * y) = a * x * σ y) ↔ u * σ u = 1) ∧ (∀ u : E, (∀ x y : E, b * (u * x) * σ (u * y) = b * x * σ y) ↔ u * σ u = 1) ∧ σ (a * b) = -(a * b) ∧ (1 : E) * σ 1 = 1 ∧ (∀ u v : E, u * σ u = 1 → v * σ v = 1 → (u * v) * σ (u * v) = 1 ∧ u⁻¹ * σ u⁻¹ = 1) ∧ (∀ t : E, t ≠ 0 → (t * (σ t)⁻¹) * σ (t * (σ t)⁻¹) = 1) := by sorry

end OMA.S_mo_178209
