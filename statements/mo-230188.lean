import Mathlib

/-!
# Arithmetic Line-Bundle Intersection Pairing: Polarization and Metric Scaling

Source: https://mathoverflow.net/questions/230188 (question body asking for
the definition and computation of intersection numbers `L̄₁ · L̄₂` of arithmetic
line bundles with Hermitian metrics).

1. Symmetric bilinear arithmetic intersection pairing: for any additive abelian
   group `P` (modeling the arithmetic Picard group `Piĉ(𝒳)`) and symmetric
   biadditive pairing `I : P →+ (P →+ ℝ)` (`∀ x y, I x y = I y x`):
   - `I (x + y) (x + y) = I x x + 2 * I x y + I y y`,
   - Polarization formula: `I x y = (I (x + y) (x + y) - I x x - I y y) / 2`,
   - Bilinear `ℤ`-homogeneity: `I (n • x) (m • y) = (n : ℝ) * (m : ℝ) * I x y`.
2. Metric scaling additivity: for positive real metric factors `c, h : ℝ`
   (`0 < c`, `0 < h`), `-Real.log (c * h) = -Real.log c + (-Real.log h)`.

What is not formalized: defining Gillet–Soulé arithmetic Chow groups `CĤ*(𝒳)`
or computing `(L̄^h)^n · (n + 1) K̄^{Ric(h)}` on arithmetic projective varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_230188

theorem main : (∀ (P : Type) [AddCommGroup P] (I : P →+ (P →+ ℝ)), (∀ x y : P, I x y = I y x) → (∀ x y : P, I (x + y) (x + y) = I x x + 2 * I x y + I y y) ∧ (∀ x y : P, I x y = (I (x + y) (x + y) - I x x - I y y) / 2) ∧ (∀ (n m : ℤ) (x y : P), I (n • x) (m • y) = (n : ℝ) * (m : ℝ) * I x y)) ∧ (∀ c h : ℝ, 0 < c → 0 < h → -Real.log (c * h) = -Real.log c + (-Real.log h)) := by sorry

end OMA.S_mo_230188
