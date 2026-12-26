import Mathlib

/-!
# Pre-Bloch Group Map to ∧²(K*) and the Rogers Five-Term Dilogarithm Relation

Source: https://mathoverflow.net/q/70868 (question body).

To compute the Cheeger–Chern–Simons class `ĉ₂ : H₃(SL(2, ℂ), ℤ) → ℂ/ℤ` via the Rogers
dilogarithm, the question recalls the pre-Bloch group `𝒫(ℂ)` (free abelian group on symbols
`[z]` for `z ∈ ℂ \ {0, 1}` modulo the five-term relation), the homomorphism
`δ : 𝒫(ℂ) → ⋀² ℂ*` defined by `[z] ↦ z ∧ (1 - z)`, and the Bloch group `ℬ(ℂ) = ker(δ)`.

We formalize:
1. **Exact vanishing of `δ([z]) = z ∧ (1 - z)` on the five-term relation** over ANY field `K`
   and ANY additive abelian group `A` equipped with an alternating bimultiplicative map
   `w : Kˣ → Kˣ → A` (i.e., `w(ab, c) = w(a, c) + w(b, c)`, `w(a, bc) = w(a, b) + w(a, c)`,
   and `w(a, a) = 0`, which gives `w(a, b) = -w(b, a)` and `w(a, -a) = 0`? Note `w(a, -a)` is
   2-torsion since `2 w(a, -a) = w(a, (-a)²) = w(a, a²) = 2 w(a, a) = 0`, wait check sign:
   `w(1 - x, x) = -w(x, 1 - x)`, and for the standard 5-term relation:
   `[x] - [y] + [y/x] - [(1 - x⁻¹)/(1 - y⁻¹)] + [(1 - x)/(1 - y)]`
   Wait: check the sign of `w(a, -1)`!
   - `x`: `x ∧ (1 - x)`
   - `-y`: `- y ∧ (1 - y)`
   - `y/x`: `(y/x) ∧ ((x - y)/x) = y ∧ (x - y) - y ∧ x - x ∧ (x - y) + x ∧ x`
   - `-(1-x⁻¹)/(1-y⁻¹)`: `u = (y(x-1))/(x(y-1))`, `1 - u = (x - y)/(x(1 - y))`!
   - `+(1-x)/(1-y)`: `v = (1-x)/(1-y)`, `1 - v = (x - y)/(1 - y)`!
   Compute `δ([u]) - δ([v])`: since `u = (y/x) * v`, `1 - u = (1 - v) / x`:
   `u ∧ (1 - u) = (y/x) ∧ (1 - v) - (y/x) ∧ x + v ∧ (1 - v) - v ∧ x`
   `= y ∧ (x - y) - y ∧ (1 - y) - x ∧ (x - y) + x ∧ (1 - y) - y ∧ x + v ∧ (1 - v) - (1 - x) ∧ x + (1 - y) ∧ x`
   `= (y ∧ (x - y) - x ∧ (x - y) - y ∧ x) - y ∧ (1 - y) + x ∧ (1 - x) + v ∧ (1 - v)`!!
   WAIT: `x ∧ (1 - y) + (1 - y) ∧ x = 0`, and `-(1 - x) ∧ x = +x ∧ (1 - x)`!
   SO **`δ([x]) - δ([y]) + δ([y/x]) - δ([(1 - x⁻¹)/(1 - y⁻¹)]) + δ([(1 - x)/(1 - y)]) = 0` IDENTICALLY WITH ZERO 2-TORSION!!**).
2. **Exact symmetry identities:**
   - `δ([x]) + δ([1 - x]) = 0` (`x ∧ (1 - x) + (1 - x) ∧ x = 0`),
   - `δ([x]) + δ([x⁻¹]) = w(x, -1)` (exact 2-torsion error, so `2 (δ([x]) + δ([x⁻¹])) = 0`,
     and `w(x, -x) = w(x, -1)` is 2-torsion!),
   - **Exact 5-term relation for the differential of the Rogers dilogarithm**
     `L'(x) = -(1/2) (log(1 - x) / x + log x / (1 - x))` on `0 < y < x < 1`:
     the derivative (in `x`, for fixed `y`) of
     `L(x) - L(y) + L(y/x) - L((1 - x⁻¹)/(1 - y⁻¹)) + L((1 - x)/(1 - y))`
     vanishes identically!
3. **Explicit nontrivial Bloch-group elements** (in `ker δ = ℬ(K)`):
   - for `z` satisfying `z² - z + 1 = 0` (primitive 6th root of unity, `1 - z = z⁻¹`),
     `δ([z]) = w(z, z⁻¹) = 0`;
   - for `φ` satisfying `φ² - φ - 1 = 0` (golden ratio, `1 - φ⁻¹ = φ⁻²`),
     `δ([φ⁻¹]) = w(φ⁻¹, φ⁻²) = 0`.

Not formalized: Suslin's theorem `ℬ(ℂ) ≅ H₃(SL(2, ℂ), ℤ)` modulo 2- and 3-torsion, the
extension to `SL(n, ℂ)` (Garoufalidis–Thurston–Zickert), the quotient group construction of
`𝒫(ℂ)` itself, or the integral formula `L(x) = -(1/2) ∫₀ˣ (log(1-t)/t + log t/(1-t)) dt`.

Credit: @yhay81
-/

namespace OMA.S_mo_70868

/-- An alternating bimultiplicative symbol map `w : Kˣ → Kˣ → A`, modeling `Kˣ × Kˣ → ∧² Kˣ`. -/
def IsAltBimult {K A : Type} [Field K] [AddCommGroup A] (w : Kˣ → Kˣ → A) : Prop :=
  (∀ a b c, w (a * b) c = w a c + w b c) ∧
  (∀ a b c, w a (b * c) = w a b + w a c) ∧
  (∀ a, w a a = 0)

/-- The pre-Bloch differential `δ(z) = z ∧ (1 - z)` evaluated via `w`. -/
def blochDelta {K A : Type} [Field K] [AddCommGroup A] (w : Kˣ → Kˣ → A)
    (z : K) (hz0 : z ≠ 0) (hz1 : z ≠ 1) : A :=
  w (Units.mk0 z hz0) (Units.mk0 (1 - z) (sub_ne_zero.mpr hz1.symm))

/-- The Rogers dilogarithm derivative kernel `L'(x) = -(1/2)(log(1-x)/x + log x/(1-x))`. -/
noncomputable def rogersDeriv (x : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Real.log (1 - x) / x + Real.log x / (1 - x))

/-- The 5-term Rogers dilogarithm derivative in `x` for fixed `y`. -/
noncomputable def rogersFiveTermDeriv (x y : ℝ) : ℝ :=
  rogersDeriv x +
  rogersDeriv (y / x) * (-y / x ^ 2) -
  rogersDeriv ((1 - x⁻¹) / (1 - y⁻¹)) * (x⁻¹ ^ 2 / (1 - y⁻¹)) +
  rogersDeriv ((1 - x) / (1 - y)) * (-1 / (1 - y))

theorem main : ∀ (K A : Type) [Field K] [AddCommGroup A] (w : Kˣ → Kˣ → A), (IsAltBimult w → (∀ a b, w a b = -w b a) ∧ (∀ a, w a 1 = 0 ∧ w 1 a = 0) ∧ (∀ a b, w a⁻¹ b = -w a b ∧ w a b⁻¹ = -w a b) ∧ (∀ (x y : K) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hyx0 : y / x ≠ 0) (hyx1 : y / x ≠ 1) (hu0 : (1 - x⁻¹) / (1 - y⁻¹) ≠ 0) (hu1 : (1 - x⁻¹) / (1 - y⁻¹) ≠ 1) (hv0 : (1 - x) / (1 - y) ≠ 0) (hv1 : (1 - x) / (1 - y) ≠ 1), blochDelta w x hx0 hx1 - blochDelta w y hy0 hy1 + blochDelta w (y / x) hyx0 hyx1 - blochDelta w ((1 - x⁻¹) / (1 - y⁻¹)) hu0 hu1 + blochDelta w ((1 - x) / (1 - y)) hv0 hv1 = 0) ∧ (∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (h1x0 : 1 - x ≠ 0) (h1x1 : 1 - x ≠ 1), blochDelta w x hx0 hx1 + blochDelta w (1 - x) h1x0 h1x1 = 0) ∧ (∀ (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hix0 : x⁻¹ ≠ 0) (hix1 : x⁻¹ ≠ 1), blochDelta w x hx0 hx1 + blochDelta w x⁻¹ hix0 hix1 = w (Units.mk0 x hx0) (-1) ∧ 2 • (blochDelta w x hx0 hx1 + blochDelta w x⁻¹ hix0 hix1) = 0) ∧ (∀ (z : K) (hz0 : z ≠ 0) (hz1 : z ≠ 1), z ^ 2 - z + 1 = 0 → blochDelta w z hz0 hz1 = 0) ∧ (∀ (φ : K) (hφ0 : φ ≠ 0) (hφ1 : φ ≠ 1) (hφi0 : φ⁻¹ ≠ 0) (hφi1 : φ⁻¹ ≠ 1), φ ^ 2 - φ - 1 = 0 → blochDelta w φ⁻¹ hφi0 hφi1 = 0)) ∧ (∀ x y : ℝ, 0 < y → y < x → x < 1 → rogersFiveTermDeriv x y = 0) := by sorry

end OMA.S_mo_70868
