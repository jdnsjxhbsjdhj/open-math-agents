import Mathlib

/-!
# Arithmetic triangle groups `(2,3,7)`, `(2,3,8)`, and `(3,3,4)` and their quaternion algebras

Source: https://mathoverflow.net/questions/145956
- Question body: Discusses Takeuchi's classification of arithmetic triangle groups, specifically
  the Hurwitz group `(2,3,7)` (detailed in Maclachlan-Reid via its quaternion algebra) and the
  closely related `(2,3,8)` and `(3,3,4)` arithmetic triangle groups.

Formalized as exact self-contained algebraic theorems in Mathlib:
1. Hyperbolic covolume `1 - 1/p - 1/q - 1/r` (in units of `π`): `(2,3,7)` gives `1/42`
   (and Hurwitz's theorem: `1/42` is the strict minimum among all integers `2 ≤ p ≤ q ≤ r`
   with `1/p + 1/q + 1/r < 1`), `(2,3,8)` gives `1/24`, and `(3,3,4)` gives `1/12 = 2 * (1/24)`.
2. The `(2,3,7)` trace field `ℚ(η)` defined by `f(X) = X^3 - X^2 - 2X + 1`: `f` is irreducible
   over `ℚ` with three distinct real roots `η₁ ∈ (1, 2)`, `η₂ ∈ (0, 1)`, `η₃ ∈ (-2, -1)`, and
   the Hilbert-symbol quaternion algebra `(-1, η^2 - 3)` over `ℝ` splits (`≃ₐ[ℝ] M₂(ℝ)`) at
   `η₁` and is a division ring (ramified) at `η₂` and `η₃`.
3. The `(2,3,8)` and `(3,3,4)` invariant trace field `K = ℚ(√2)`: using `K = ℚ[X]/(X^2 - 2)`
   (or concretely `QuadraticAlgebra ℚ 2 0` with `s = ⟨0, 1⟩`, `s^2 = 2`), the quaternion
   algebras `(-3, s)_K`, `(-1, s)_K`, and `(-1, s - 1)_K` are pairwise isomorphic as
   `K`-algebras (`(-3, s)_K ≃ₐ[K] (-1, s)_K ≃ₐ[K] (-1, s - 1)_K`), split at `+√2`
   (`≃ₐ[ℝ] M₂(ℝ)`) and ramified (division ring) at `-√2`.
4. Explicit realization of `Δ(3,3,4)` inside `Δ(2,3,8)` in `SL(2, ℝ)` via the image of
   `(-3, √2)_{ℚ(√2)}`: matrices `x, y, g ∈ SL(2, ℝ)` satisfying `x^3 = y^3 = (x*y)^4 = -1`,
   `g^2 = -1`, `g * x * g⁻¹ = y`, `g * y * g⁻¹ = x`, `(g * x)^8 = -1`,
   `tr(x) = tr(y) = 1`, `tr(x * y) = -√2`, and `tr(g * x) = -√(2 + √2)`.

Not formalized: congruence subgroups, maximal orders, discreteness/cocompactness of `Δ(p,q,r)`,
or the full Takeuchi classification list.

Credit: @yhay81
-/

namespace OMA.S_mo_145956

/-- `ℚ(√2)` realized as `QuadraticAlgebra ℚ 2 0` (with generator `√2 = ⟨0, 1⟩`). -/
abbrev QSqrt2 := QuadraticAlgebra ℚ 2 0

/-- The generator `√2` in `ℚ(√2)`. -/
def s2 : QSqrt2 := ⟨0, 1⟩

/-- The defining cubic `X^3 - X^2 - 2X + 1` of `2 cos(π/7)`. -/
noncomputable def poly237 : Polynomial ℚ :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - 2 * Polynomial.X + 1

/-- Explicit `SL(2, ℝ)` matrices realizing `Δ(3,3,4) ◁ Δ(2,3,8)`. -/
noncomputable def matU1 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -3], ![1, 0]]

noncomputable def matU2 : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := Real.sqrt 2
  let b := Real.sqrt (3 * s)
  ![![(2 / 3) * b, -(2 * s + 1)], ![(2 * s + 1) / 3, -(2 / 3) * b]]

noncomputable def matX : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 + matU1)

noncomputable def matY : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 + matU2)

noncomputable def matG : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt (4 * (2 + Real.sqrt 2))) • (matU1 + matU2)

theorem main : ((1 : ℚ) - 1 / 2 - 1 / 3 - 1 / 7 = 1 / 42 ∧ (1 : ℚ) - 1 / 2 - 1 / 3 - 1 / 8 = 1 / 24 ∧ (1 : ℚ) - 1 / 3 - 1 / 3 - 1 / 4 = 1 / 12 ∧ ∀ p q r : ℕ, 2 ≤ p → p ≤ q → q ≤ r → (1 : ℚ) / p + 1 / q + 1 / r < 1 → (1 : ℚ) / 42 ≤ 1 - 1 / p - 1 / q - 1 / r) ∧ (Irreducible poly237 ∧ ∃ η₁ η₂ η₃ : ℝ, η₃ ∈ Set.Ioo (-2 : ℝ) (-1) ∧ η₂ ∈ Set.Ioo (0 : ℝ) 1 ∧ η₁ ∈ Set.Ioo (1 : ℝ) 2 ∧ η₁ ^ 3 - η₁ ^ 2 - 2 * η₁ + 1 = 0 ∧ η₂ ^ 3 - η₂ ^ 2 - 2 * η₂ + 1 = 0 ∧ η₃ ^ 3 - η₃ ^ 2 - 2 * η₃ + 1 = 0 ∧ Nonempty (QuaternionAlgebra ℝ (-1) 0 (η₁ ^ 2 - 3) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ∧ (∀ z : QuaternionAlgebra ℝ (-1) 0 (η₂ ^ 2 - 3), z ≠ 0 → IsUnit z) ∧ (∀ z : QuaternionAlgebra ℝ (-1) 0 (η₃ ^ 2 - 3), z ≠ 0 → IsUnit z)) ∧ (Nonempty (QuaternionAlgebra QSqrt2 (-3) 0 s2 ≃ₐ[QSqrt2] QuaternionAlgebra QSqrt2 (-1) 0 s2) ∧ Nonempty (QuaternionAlgebra QSqrt2 (-1) 0 s2 ≃ₐ[QSqrt2] QuaternionAlgebra QSqrt2 (-1) 0 (s2 - 1)) ∧ Nonempty (QuaternionAlgebra ℝ (-3) 0 (Real.sqrt 2) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) ∧ (∀ z : QuaternionAlgebra ℝ (-3) 0 (-Real.sqrt 2), z ≠ 0 → IsUnit z)) ∧ (matX.det = 1 ∧ matY.det = 1 ∧ matG.det = 1 ∧ matX ^ 3 = -1 ∧ matY ^ 3 = -1 ∧ (matX * matY) ^ 4 = -1 ∧ matG ^ 2 = -1 ∧ matG * matX * matG⁻¹ = matY ∧ matG * matY * matG⁻¹ = matX ∧ (matG * matX) ^ 8 = -1 ∧ matX.trace = 1 ∧ matY.trace = 1 ∧ (matX * matY).trace = -Real.sqrt 2 ∧ (matG * matX).trace = -Real.sqrt (2 + Real.sqrt 2)) := by sorry

end OMA.S_mo_145956
