import Mathlib

/-!
# Curvilinear Hyperbolic Triangle Angles, Schwarz Reflection, and Conformality

Source: https://mathoverflow.net/q/312263 (question body).

The question asks how to improve numerical precision of a conformal map
`f : T -> H` between two curvilinear triangles with vertex angles
`pi/5`, `pi/4`, and `pi/2`, where `H` has one circular arc of angle
`pi/20 = 9 degrees`, using a real-coefficient polynomial approximation `p(z)`
that maps the real axis to itself.

We formalize the four exact analytic-geometric properties present in this setup:
1. Hyperbolic triangle angle defect: `pi/5 + pi/4 + pi/2 = 19*pi/20 < pi`, so the
   Gauss-Bonnet hyperbolic area defect equals `pi - (pi/5 + pi/4 + pi/2) = pi/20`,
   matching the circular arc angle (`9` degrees out of `180`).
2. Schwarz reflection for real-coefficient polynomials: if `p : Polynomial R`
   is evaluated in `C` via `Polynomial.aeval`, then `p(star z) = star (p z)` for
   all `z : C`, hence `p` maps the real axis into itself (`(p x).im = 0` for
   `x : R`), and its formal derivative also maps the real axis into itself.
3. Conformality (norm scaling and angle preservation) of multiplication by any
   nonzero complex derivative `w = f'(z0) ≠ 0`: `‖w * v‖ = ‖w‖ * ‖v‖`, and the
   cosine-similarity numerator/denominator `(w * a * star (w * b)).re / (‖w * a‖ * ‖w * b‖)`
   equals `(a * star b).re / (‖a‖ * ‖b‖)`.
4. Uniform boundary approximation implies uniform modulus approximation: if
   `∀ z ∈ S, ‖f z - p z‖ ≤ ε`, then `∀ z ∈ S, |‖f z‖ - ‖p z‖| ≤ ε`.

Not stated: numerical high-precision conformal mapping algorithms (e.g.,
Schwarz-Christoffel or lightning/AAA rational approximation) and boundary
regularity of Riemann maps on analytic arcs.

Credit: @yhay81
-/

namespace OMA.S_mo_312263

theorem main : (Real.pi / 5 + Real.pi / 4 + Real.pi / 2 = 19 * Real.pi / 20 ∧ Real.pi - (Real.pi / 5 + Real.pi / 4 + Real.pi / 2) = Real.pi / 20 ∧ 0 < Real.pi / 20 ∧ (180 : ℝ) / 20 = 9) ∧ (∀ (p : Polynomial ℝ) (z : ℂ) (x : ℝ), Polynomial.aeval (star z) p = star (Polynomial.aeval z p) ∧ (Polynomial.aeval (x : ℂ) p).im = 0 ∧ (Polynomial.aeval (x : ℂ) (Polynomial.derivative p)).im = 0) ∧ (∀ (w a b : ℂ), w ≠ 0 → ‖w * a‖ = ‖w‖ * ‖a‖ ∧ (w * a * star (w * b)).re / (‖w * a‖ * ‖w * b‖) = (a * star b).re / (‖a‖ * ‖b‖)) ∧ (∀ (f p : ℂ → ℂ) (S : Set ℂ) (ε : ℝ), (∀ z ∈ S, ‖f z - p z‖ ≤ ε) → ∀ z ∈ S, |‖f z‖ - ‖p z‖| ≤ ε) := by sorry

end OMA.S_mo_312263
