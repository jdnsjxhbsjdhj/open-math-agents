import Mathlib

/-!
# Plurigenera, Semicontinuity with Euler Characteristic, and Curve Kodaira Trichotomy

Source: https://mathoverflow.net/questions/103387 (question body asking about
nonnegative Kodaira dimension of the generic fiber of a smooth projective family
when the special fiber has nonnegative Kodaira dimension).

1. Semicontinuity + constant Euler characteristic: if `h⁰_t ≤ h⁰_0`, `h¹_t ≤ h¹_0`,
   and `h⁰_t - h¹_t = h⁰_0 - h¹_0` (e.g. a smooth projective family of curves),
   then `h⁰_t = h⁰_0` and `h¹_t = h¹_0`; in particular `h¹_0 = 0` forces
   `h⁰_t = h⁰_0` directly without invariance of plurigenera!
2. Monotonicity of nonnegativity of Kodaira dimension: if `P₀ m ≤ P₁ m` for all
   `m ≥ 1`, then `(∃ m ≥ 1, 0 < P₀ m) → (∃ m ≥ 1, 0 < P₁ m)`.
3. Smooth curve plurigenera trichotomy from Riemann–Roch
   (`h⁰(ω^{⊗ m}) - h¹(ω^{⊗ m}) = (2m - 1)(g - 1)` for `m ≥ 1`, with `h¹ = 0` for
   `g ≥ 2, m ≥ 2`):
   - `g = 0`: `h⁰ = 0` for all `m ≥ 1` (`κ = -∞`).
   - `g = 1`: `h⁰ = 1` for all `m ≥ 1` (`κ = 0`).
   - `g ≥ 2`: `h⁰ = (2m - 1)(g - 1)` grows strictly linearly for `m ≥ 2` (`κ = 1`),
     and `h⁰(ω^{⊗ m}) ≥ 3` for `m ≥ 2`.

What is not formalized: Siu's theorem on deformation invariance of plurigenera
for higher-dimensional smooth projective families.

Credit: @yhay81
-/

namespace OMA.S_mo_103387

theorem main : (∀ h0t h00 h1t h10 : ℤ, 0 ≤ h1t → h10 = 0 → h0t ≤ h00 → h1t ≤ h10 → h0t - h1t = h00 - h10 → h0t = h00 ∧ h1t = 0) ∧ (∀ (P₀ P₁ : ℕ → ℕ), (∀ m : ℕ, 1 ≤ m → P₀ m ≤ P₁ m) → (∃ m : ℕ, 1 ≤ m ∧ 0 < P₀ m) → (∃ m : ℕ, 1 ≤ m ∧ 0 < P₁ m)) ∧ (∀ (g : ℕ) (h0 h1 : ℕ → ℤ), (∀ m : ℕ, 1 ≤ m → h0 m - h1 m = (2 * (m : ℤ) - 1) * ((g : ℤ) - 1)) → (g = 0 → (∀ m : ℕ, 1 ≤ m → h0 m = 0) → ∀ m : ℕ, 1 ≤ m → h1 m = 2 * (m : ℤ) - 1) ∧ (g = 1 → (∀ m : ℕ, 1 ≤ m → h1 m = 1) → ∀ m : ℕ, 1 ≤ m → h0 m = 1) ∧ (2 ≤ g → (∀ m : ℕ, 2 ≤ m → h1 m = 0) → (∀ m : ℕ, 2 ≤ m → h0 m = (2 * (m : ℤ) - 1) * ((g : ℤ) - 1) ∧ 3 ≤ h0 m ∧ h0 m < h0 (m + 1)))) := by sorry

end OMA.S_mo_103387
