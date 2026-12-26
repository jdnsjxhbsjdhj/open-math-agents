import Mathlib

/-!
# Simultaneous vanishing of five Hopf focus values in the nonlinear SIRS model

Source: https://arxiv.org/html/2609.38874v1#S5.SS6.SSS3
(Pei Yu, Wanyue Tang and Yanni Zeng, A codimension-5 Hopf bifurcation yielding 5 limit cycles in
a SIRS epidemic model with nonlinear incidence rate, Section 5.1 eqs. (29)-(35) and Conjecture 5.9)
Credit: @TurtlesMaster1

For positive real parameters `a, ξ, η, g, D`, set
`m = 1 + a + ξ`, `n = ξ + η`, `r = (g + 1) / a`, `s = (1 + D) / g`,
`X = a * g / ((a + 1) * (g + 1) + a * D)`, `K = n * g / η`, and `B = ξ / η`,
and consider the analytic planar SIRS vector field near `(x, y) = (1, 1)`:
`dx/dt = K * x ^ m / (1 + B * x ^ n) * (X⁻¹ - x - s * y) - r * x`, `dy/dt = x - y`.

Strict admissibility (eq. (32), rewritten via eq. (39)) requires `A₂ > 0`, `A₃ > 0`, and either
`A₁ > 0` (Case A) or `A₁ < 0` (Case B), where
`A₁ = a * D - ξ * (g + 1)`, `A₂ = a * (D + g + 1) - g * (g + 1)`, and `A₃ = g * (g + 1) - a * (D + 1)`.
Under these conditions `(1, 1)` is a Hopf equilibrium: the linear transformation
`x = 1 + u`, `y = 1 + (u - √D * v) / (1 + D)` puts the linear part into the standard Jordan form
`(√D * v, -√D * u)` with `√D > 0`.

By the Poincaré-Lyapunov theorem (and invariance of focus-value vanishing under regular positive
time rescaling `1 + B * x ^ n > 0`), the simultaneous vanishing of the first five focus values
`v₁ = v₂ = v₃ = v₄ = v₅ = 0` (equivalently `Re c_j = 0` for `j = 1, ..., 5` in the formal Hopf
normal form `dz/dt = i ω z + ∑_{j=1}^5 c_j z |z|^{2j} + O(|z|^{12})`) holds if and only if there
exists a degree-12 formal Lyapunov polynomial `H(u, v) = u^2 + v^2 + ∑_{3 ≤ i+j ≤ 12} c_{i,j} u^i v^j`
in Jordan coordinates whose orbital derivative `∂H/∂u · P + ∂H/∂v · Q` is `O((max |u| |v|)^13)`
in a neighborhood of `(0, 0)`. This includes any point where the sixth focus value also vanishes.

Conjecture 5.9 asserts that no strictly admissible tuple `(a, ξ, η, g, D)` in either Case A or
Case B makes all five focus values vanish simultaneously.
-/

namespace OMA.S_sirs_codimension_six_hopf

open BigOperators

/-- Strict admissibility conditions of eq. (32) / eq. (39) in Yu, Tang and Zeng (2026):
positive `(a, ξ, η, g, D)` with `A₂ > 0`, `A₃ > 0`, and either `A₁ > 0` (Case A) or `A₁ < 0`
(Case B). -/
def StrictlyAdmissible (a ξ η g D : ℝ) : Prop :=
  0 < a ∧ 0 < ξ ∧ 0 < η ∧ 0 < g ∧ 0 < D ∧
    0 < a * (D + g + 1) - g * (g + 1) ∧
    0 < g * (g + 1) - a * (D + 1) ∧
    (0 < a * D - ξ * (g + 1) ∨ a * D - ξ * (g + 1) < 0)

/-- The `x`-component of the normalized planar SIRS vector field near `(1, 1)`. -/
noncomputable def fieldX (a ξ η g D x y : ℝ) : ℝ :=
  let m := 1 + a + ξ
  let n := ξ + η
  let r := (g + 1) / a
  let s := (1 + D) / g
  let X := a * g / ((a + 1) * (g + 1) + a * D)
  let K := n * g / η
  let B := ξ / η
  K * x ^ m / (1 + B * x ^ n) * (X⁻¹ - x - s * y) - r * x

/-- The `y`-component of the normalized planar SIRS vector field. -/
def fieldY (x y : ℝ) : ℝ :=
  x - y

/-- The `u`-component of the vector field in shifted Jordan coordinates
`x = 1 + u`, `y = 1 + (u - √D * v) / (1 + D)`. -/
noncomputable def jordanP (a ξ η g D u v : ℝ) : ℝ :=
  fieldX a ξ η g D (1 + u) (1 + (u - Real.sqrt D * v) / (1 + D))

/-- The `v`-component of the vector field in shifted Jordan coordinates
`x = 1 + u`, `y = 1 + (u - √D * v) / (1 + D)`. -/
noncomputable def jordanQ (a ξ η g D u v : ℝ) : ℝ :=
  (jordanP a ξ η g D u v -
      (1 + D) * fieldY (1 + u) (1 + (u - Real.sqrt D * v) / (1 + D))) /
    Real.sqrt D

/-- Partial derivative with respect to `u` of the formal Lyapunov polynomial
`H(u, v) = u^2 + v^2 + ∑_{3 ≤ i + j ≤ 12} c i j * u^i * v^j`. -/
def lyapDerivU (c : Fin 13 → Fin 13 → ℝ) (u v : ℝ) : ℝ :=
  2 * u + ∑ i : Fin 13, ∑ j : Fin 13,
    if 3 ≤ i.val + j.val ∧ i.val + j.val ≤ 12 then
      (i.val : ℝ) * c i j * u ^ (i.val - 1) * v ^ j.val
    else 0

/-- Partial derivative with respect to `v` of the formal Lyapunov polynomial
`H(u, v) = u^2 + v^2 + ∑_{3 ≤ i + j ≤ 12} c i j * u^i * v^j`. -/
def lyapDerivV (c : Fin 13 → Fin 13 → ℝ) (u v : ℝ) : ℝ :=
  2 * v + ∑ i : Fin 13, ∑ j : Fin 13,
    if 3 ≤ i.val + j.val ∧ i.val + j.val ≤ 12 then
      (j.val : ℝ) * c i j * u ^ i.val * v ^ (j.val - 1)
    else 0

/-- Orbital derivative `∂H/∂u · P + ∂H/∂v · Q` along the Jordan-coordinate vector field. -/
noncomputable def orbitalDeriv (a ξ η g D : ℝ) (c : Fin 13 → Fin 13 → ℝ) (u v : ℝ) : ℝ :=
  lyapDerivU c u v * jordanP a ξ η g D u v +
    lyapDerivV c u v * jordanQ a ξ η g D u v

/-- Simultaneous vanishing of the first five Hopf focus values `v₁ = v₂ = v₃ = v₄ = v₅ = 0` at
the equilibrium `(1, 1)` (including points where `v₆` also vanishes), expressed via the
Poincaré-Lyapunov existence of a degree-12 formal Lyapunov polynomial whose orbital derivative
vanishes to order 12 at the origin. -/
def FirstFiveFocusValuesVanish (a ξ η g D : ℝ) : Prop :=
  ∃ (c : Fin 13 → Fin 13 → ℝ) (C δ : ℝ), 0 < δ ∧
    ∀ u v : ℝ, |u| < δ → |v| < δ →
      |orbitalDeriv a ξ η g D c u v| ≤ C * (max |u| |v|) ^ 13

/-- Conjecture 5.9 of Yu, Tang and Zeng (2026): no strictly admissible tuple `(a, ξ, η, g, D)`
in Case A or Case B makes all five focus values `v₁, v₂, v₃, v₄, v₅` vanish simultaneously. -/
theorem main :
    ¬ ∃ a ξ η g D : ℝ,
      StrictlyAdmissible a ξ η g D ∧ FirstFiveFocusValuesVanish a ξ η g D := by
  sorry

end OMA.S_sirs_codimension_six_hopf
