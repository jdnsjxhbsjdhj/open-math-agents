/-
Semistable vector bundles on curves: slope seesaw, twist invariance, and μ ≤ g - 1 threshold

Source: https://mathoverflow.net/questions/185580
For a complete algebraic curve B of genus g and a semistable locally free
sheaf E of rank r with slope μ(E) = deg(E)/r ≤ g - 1, the question asks
whether there exists a degree-0 line bundle L with H⁰(B, E ⊗ L) = 0 (noting
that for r = 1 this always holds). A comment cites Raynaud's paper: the answer
is yes for r = 2, and no in general for higher ranks.

We formalize the exact slope, semistability, twist, and Riemann–Roch
numerical theorems behind the question's hypotheses:
1. Slope seesaw for short exact sequences 0 → E₁ → E → E₂ → 0:
   With r₁, r₂ ≥ 1, μ(d, r) = (d : ℚ) / (r : ℚ):
   min (μ(d₁, r₁)) (μ(d₂, r₂)) ≤ μ(d₁ + d₂, r₁ + r₂) ≤ max (μ(d₁, r₁)) (μ(d₂, r₂)),
   and if μ(d₁, r₁) < μ(d₂, r₂), then BOTH inequalities are strict!
2. Line-bundle twist identity E ⊗ L (deg(E ⊗ L) = d + r * l, rk = r):
   For ALL r ≥ 1, d, l : ℤ, μ(d + r * l, r) = μ(d, r) + l.
   In particular, twisting by a degree-0 line bundle (l = 0) leaves slope
   unchanged, and twisting by ANY line bundle preserves semistability
   (every subbundle inequality μ(d', r') ≤ μ(d, r) iff μ(d' + r'*l, r') ≤ μ(d + r*l, r))!
3. Negative-slope global-section vanishing:
   If E is semistable and μ(D, R) < 0, then no degree-0 line bundle O ↪ E
   (rank 1, degree 0) can occur as a subbundle (0 ≤ μ(D, R) < 0 is impossible).
4. Riemann–Roch threshold equivalence:
   For ANY genus g : ℕ, rank r ≥ 1, and degree d : ℤ:
   χ(E) = d + r * (1 - g) ≤ 0 ↔ μ(d, r) ≤ (g : ℚ) - 1!
   (This is precisely why μ(E) ≤ g - 1 is the exact threshold allowing h⁰ = 0!)

Not formalized: Raynaud's existence theorem for r = 2 or theta-divisor
counterexamples for higher rank r ≥ 3.

Conventions: Slopes over ℚ; degrees over ℤ; ranks over ℕ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_185580

/-- Slope μ(E) = deg(E) / rk(E) of a vector bundle on a curve. -/
def slope (d : ℤ) (r : ℕ) : ℚ := (d : ℚ) / (r : ℚ)

/-- Riemann-Roch Euler characteristic χ(E) = deg(E) + rk(E) * (1 - g) on a genus-g curve. -/
def curveChi (g : ℕ) (d : ℤ) (r : ℕ) : ℤ := d + (r : ℤ) * (1 - (g : ℤ))

theorem main : (∀ (d₁ d₂ : ℤ) (r₁ r₂ : ℕ), 1 ≤ r₁ → 1 ≤ r₂ → min (slope d₁ r₁) (slope d₂ r₂) ≤ slope (d₁ + d₂) (r₁ + r₂) ∧ slope (d₁ + d₂) (r₁ + r₂) ≤ max (slope d₁ r₁) (slope d₂ r₂) ∧ (slope d₁ r₁ < slope d₂ r₂ → slope d₁ r₁ < slope (d₁ + d₂) (r₁ + r₂) ∧ slope (d₁ + d₂) (r₁ + r₂) < slope d₂ r₂)) ∧ (∀ (d l : ℤ) (r : ℕ), 1 ≤ r → slope (d + (r : ℤ) * l) r = slope d r + (l : ℚ)) ∧ (∀ (d d' l : ℤ) (r r' : ℕ), 1 ≤ r → 1 ≤ r' → (slope d' r' ≤ slope d r ↔ slope (d' + (r' : ℤ) * l) r' ≤ slope (d + (r : ℤ) * l) r)) ∧ (∀ (D : ℤ) (R : ℕ), 1 ≤ R → slope D R < 0 → ¬ (slope 0 1 ≤ slope D R)) ∧ (∀ (g : ℕ) (d : ℤ) (r : ℕ), 1 ≤ r → (curveChi g d r ≤ 0 ↔ slope d r ≤ (g : ℚ) - 1)) := by sorry

end OMA.S_mo_185580
