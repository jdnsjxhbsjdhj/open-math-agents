import Mathlib

/-!
# Congruence for the rational multiplier in Boyd's conjecture on Mahler measures of elliptic curves

Source: https://arxiv.org/abs/2612.29574
Credit: @Pampasgras

M. Rogers, Predicting the rational numbers in Beilinson's conjecture for elliptic curves,
arXiv:2612.29574v1, Conjecture 1, with the definitions of its Section 1 and Section 2.1.

Let `k ≠ 4` be a positive integer, `P_k(x, y) = k + x + 1/x + y + 1/y`, and let `E_k` be the elliptic curve
`y^2 = x^3 + (k^2 - 8) x^2 + 16 x`, which is isomorphic to `P_k = 0`, of conductor `N`. Suppose that
`m(P_k) = r_k L'(E_k, 0)` with `r_k = a_k / b_k` rational and in lowest terms. Then for every prime `p ≥ 5` not
dividing `N k`

  `a_k S_p(k) ≡ b_k e_k k M_p(k)  (mod p)`,

where `M_p(k) = (k^(p-1) - 1)/p - ∑_{n=1}^{(p-1)/2} binom(2n, n)^2 k^(-2n) / (2n)`,
`S_p(k) = ∑_{a=1}^{p-1} a⁻¹ [a/p]`, `[c]` is the minus modular symbol of `E_k`, and `e_k = 1/2` if `k ≤ 3` or `16 ∣ k`,
`e_k = 1` otherwise.

## The sign of the modular symbol: this file follows the paper, not the text on the problem page

Section 2.1 of the paper defines
`[c] = (1/Ω⁻) Im (2πi ∫_{i∞}^c f(τ) dτ)`, with a plus sign. The text on the problem page
(https://lefttosolve.com/p/boyd-mahler-rational-multiplier-congruence) has `[c] = -(1/Ω⁻) Im (...)`, with a minus sign.
That contradicts the paper, and with the minus sign the congruence is false. Example: `k = 1`, `p = 7`, where
`N = 15`, `r_1 = 1` and `e_1 = 1/2`. The paper's sign gives `[a/7] = 0, 1/2, 1/2, -1/2, -1/2, 0` for `a = 1, ..., 6`, so
`S_7 = 2`; also `M_7 = 4`, and `S_7 = 2 = e_1 M_7`. The other sign gives `S_7 = -2 = 5`, which is not `2`.
The paper's own example `k = 7`, `p = 5` with `[a/5] = 0, 2, -2, 0` also needs the plus sign. In a numerical test of 25 pairs
`(k, p)` with `k` in `{1, 2, 3, 5, 7, 8, 12, 16, 32}` the congruence holds in all 25 with the paper's sign. With the other sign it
fails in 23, and in the remaining two, `(12, 5)` and `(16, 11)`, both sides are `0`.

## Conventions

* Every auxiliary object is introduced by a universal quantifier over a condition that determines it, and it
  always exists, so no hypothesis of `main` restricts `k` or `p` beyond the source.
  - `W` is a global minimal Weierstrass model of `E_k` over `ℤ`: an integral model whose discriminant has the least
    absolute value. As `ℤ` is a principal ideal domain this is the same as being minimal at every prime (Silverman, The
    Arithmetic of Elliptic Curves, VIII.8.3), and `W` is unique up to changes of variables over `ℤ`, which do not
    change `c₄`, `c₆` and the discriminant, the only data of `W` used here.
  - `Λ` is the lattice of periods of the Néron differential `dx / (2y + a₁ x + a₃)` of `W`. Completing the
    square gives `Y^2 = 4 X^3 - (c₄/12) X - c₆/216` with `X = x + b₂/12`, `Y = 2y + a₁ x + a₃`, so `Λ` is the lattice
    with `g₂ = c₄/12` and `g₃ = c₆/216`. By the uniformization theorem it exists and is unique.
  - `Ω` is `Ω⁻`: `i Ω⁻` generates the purely imaginary periods and `Ω⁻ > 0`.
  - `L` is the entire function that continues the L-series of `E_k`. It exists because `E_k` is modular, and it is
    unique. The hypothesis `m(P_k) = r L'(E_k, 0)` uses its derivative at `0`.
* The coefficients `a_n` are those of Mathlib's `WeierstrassCurve.LFunction`, the Euler product over all primes with
  the correct factors at the bad primes. By the modularity theorem `∑ a_n q^n` is the newform attached to `E_k`.
* `p ∤ N` is written `p ∤ Δ(W)`: a prime divides the conductor exactly when the reduction is bad, that is,
  when it divides the minimal discriminant.
* `r.num` and `r.den` are `a_k` and `b_k`.
* The congruence is an equality in the field `ZMod p`. `S_p(k)` is an element of that field in the source, so the
  symbols `[a/p]` are rational numbers with denominators prime to `p`. This is part of the conclusion of `main` and
  adds nothing: `[a/p]` is rational by the theorem of Manin and Drinfeld. For `p ∤ N` the cusp `a/p` is equivalent to
  `0`, and `[0] = 0`, so `[a/p]` is half an integer up to the Manin constant and the degree of an isogeny between `E_k` and
  the optimal curve. The first is prime to `p` by a theorem of Mazur. So is the second for `p ≥ 5`: `E_k` has the
  rational point `(4, 4k)` of order 4, and there is no rational cyclic isogeny of degree `4p` over `ℚ` (Mazur, Kenku).
-/

namespace OMA.S_boyd_mahler_rational_multiplier_congruence

open MeasureTheory
open scoped BigOperators

noncomputable section

/-! ## The Mahler measure -/

/-- The Laurent polynomial `P_k(x, y) = k + x + 1/x + y + 1/y`. -/
def P (k : ℕ) (x y : ℂ) : ℂ := k + x + x⁻¹ + y + y⁻¹

/-- The logarithmic Mahler measure `m(P_k)`: the average of `log |P_k|` over the torus `|x| = |y| = 1`, with
`x = exp(i s)` and `y = exp(i t)`. -/
def mahlerMeasure (k : ℕ) : ℝ :=
  (1 / (2 * Real.pi) ^ 2) * ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
    Real.log ‖P k (Complex.exp (s * Complex.I)) (Complex.exp (t * Complex.I))‖

/-! ## The elliptic curve, its Néron periods and its L-function -/

/-- `E_k : y^2 = x^3 + (k^2 - 8) x^2 + 16 x`, the equation given in the source. -/
def E (k : ℕ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (k : ℚ) ^ 2 - 8
  a₃ := 0
  a₄ := 16
  a₆ := 0

/-- `W` is a Weierstrass model of `E` with coefficients in `ℤ`. -/
def IsIntegralModel (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) : Prop :=
  ∃ C : WeierstrassCurve.VariableChange ℚ, C • E = W.map (Int.castRingHom ℚ)

/-- `W` is a global minimal model of `E`: its discriminant has the least absolute value among all integral
models. -/
def IsGlobalMinimalModel (W : WeierstrassCurve ℤ) (E : WeierstrassCurve ℚ) : Prop :=
  IsIntegralModel W E ∧ ∀ W' : WeierstrassCurve ℤ, IsIntegralModel W' E → |W.Δ| ≤ |W'.Δ|

/-- `Λ` spans the lattice of periods of `dx / (2y + a₁ x + a₃)` on `W`. -/
def IsNeronPeriodLattice (W : WeierstrassCurve ℤ) (Λ : PeriodPair) : Prop :=
  Λ.g₂ = (W.c₄ : ℂ) / 12 ∧ Λ.g₃ = (W.c₆ : ℂ) / 216

/-- `Ω = Ω⁻`: `i Ω` is the purely imaginary period with the least positive imaginary part, hence a generator of the
purely imaginary periods. -/
def IsMinusPeriod (Λ : PeriodPair) (Ω : ℝ) : Prop :=
  IsLeast {t : ℝ | 0 < t ∧ (t : ℂ) * Complex.I ∈ Λ.lattice} Ω

/-- `L` is the entire function that agrees with the L-series of `E` in its half-plane of absolute convergence. -/
def IsEntireLFunction (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-! ## The minus modular symbol -/

/-- The newform attached to `E`: `f(τ) = ∑ a_n exp(2πi n τ)`, where the `a_n` are the coefficients of the L-function
of `E` (and `a_0 = 0`). -/
def newform (E : WeierstrassCurve ℚ) (τ : ℂ) : ℂ :=
  ∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * τ)

/-- The integral of `f(τ) dτ` from `i∞` down to the cusp `c`, along the vertical line `τ = c + i t`. The minus sign
is there because `t` runs from `∞` to `0`. -/
def integralFromInfinity (f : ℂ → ℂ) (c : ℚ) : ℂ :=
  -∫ t in Set.Ioi (0 : ℝ), f (c + t * Complex.I) * Complex.I

/-- The minus modular symbol `[c] = (1/Ω⁻) Im (2πi ∫_{i∞}^c f(τ) dτ)`, with the sign of Section 2.1 of the paper. -/
def modularSymbol (E : WeierstrassCurve ℚ) (Ω : ℝ) (c : ℚ) : ℝ :=
  (1 / Ω) * (2 * Real.pi * Complex.I * integralFromInfinity (newform E) c).im

/-! ## The two finite sums -/

/-- `M_p(k)` in `ZMod p`. The first term is the Fermat quotient `(k^(p-1) - 1)/p`, an exact division of natural numbers when
`p ∤ k`; the denominators `2n ≤ p - 1` are nonzero modulo `p`. -/
def truncatedMahler (k p : ℕ) [Fact p.Prime] : ZMod p :=
  (((k ^ (p - 1) - 1) / p : ℕ) : ZMod p) -
    ∑ n ∈ Finset.Icc 1 ((p - 1) / 2),
      ((2 * n).choose n : ZMod p) ^ 2 * ((k : ZMod p)⁻¹ ^ (2 * n) / ((2 * n : ℕ) : ZMod p))

/-- `S_p = ∑_{a=1}^{p-1} a⁻¹ s_a` in `ZMod p`, for rational numbers `s_a` with denominators prime to `p`. -/
def symbolSum (p : ℕ) [Fact p.Prime] (s : ℕ → ℚ) : ZMod p :=
  ∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p)⁻¹ * (s a : ZMod p)

/-- `e_k = 1/2` if `k ≤ 3` or `16 ∣ k`, and `e_k = 1` otherwise, in `ZMod p`. -/
def periodFactor (k p : ℕ) [Fact p.Prime] : ZMod p := if k ≤ 3 ∨ 16 ∣ k then 2⁻¹ else 1

/-- Conjecture 1 of arXiv:2612.29574. For every positive integer `k ≠ 4`: if `m(P_k) = r L'(E_k, 0)` with `r` rational,
then for every prime `p ≥ 5` that divides neither the conductor of `E_k` nor `k`, the modular symbols `[a/p]` are
rational numbers `s_a` with denominators prime to `p`, and `a_k S_p(k) = b_k e_k k M_p(k)` in `ZMod p`, where
`r = a_k / b_k` in lowest terms. -/
theorem main :
    ∀ k : ℕ, 0 < k → k ≠ 4 →
    ∀ W : WeierstrassCurve ℤ, IsGlobalMinimalModel W (E k) →
    ∀ Λ : PeriodPair, IsNeronPeriodLattice W Λ →
    ∀ Ω : ℝ, IsMinusPeriod Λ Ω →
    ∀ L : ℂ → ℂ, IsEntireLFunction (E k) L →
    ∀ r : ℚ, (mahlerMeasure k : ℂ) = r * deriv L 0 →
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ¬ (p : ℤ) ∣ W.Δ → ¬ p ∣ k →
      ∃ s : ℕ → ℚ,
        (∀ a ∈ Finset.Icc 1 (p - 1),
          (s a : ℝ) = modularSymbol (E k) Ω ((a : ℚ) / p) ∧ ¬ p ∣ (s a).den) ∧
        (r.num : ZMod p) * symbolSum p s =
          (r.den : ZMod p) * periodFactor k p * k * truncatedMahler k p := by
  sorry

end

end OMA.S_boyd_mahler_rational_multiplier_congruence
