import Mathlib

/-!
# Mirror Quintic Periods and Integrality of the Mirror Map

Source: https://mathoverflow.net/q/270498 (question body and comment C0).

In mirror symmetry, the mirror quintic family (comment C0) has fundamental period
`f₀(z) = ∑_{n=0}^∞ ((5n)! / (n!)⁵) zⁿ` and logarithmic period
`f₁(z) = ∑_{n=1}^∞ ((5n)! / (n!)⁵) (5 H_{5n} - 5 H_n) zⁿ` around the large
complex-structure limit `z = 0`, where `H_m = ∑_{j=1}^m 1/j`. The mirror map
`q(z) = z exp(f₁(z) / f₀(z))` and its compositional inverse `z(q)` empirically exhibit
integer Taylor coefficients (proven for the quintic by Lian-Yau and Krattenthaler-Rivoal).

We formalize (rigorously in `ℕ` and `ℚ`):
1. **Exact integrality of the fundamental period coefficients:** `(n!)⁵ ∣ (5n)!` for all
   `n : ℕ` (via the 5-part multinomial coefficient!).
2. **Exact leading coefficients of `f₀(z)` and `f₁(z)` (`n = 0, 1, 2, 3`):**
   - `f₀ = 1 + 120 z + 113400 z² + 168168000 z³ + O(z⁴)`,
   - `f₁ = 770 z + 810225 z² + (3745679000 / 3) z³ + O(z⁴)`.
3. **Exact integrality of `g(z) = f₁(z) / f₀(z)` up to `z²`, the mirror map `q(z)` up to `z⁴`,
   and the inverse mirror map `z(q)` up to `q⁴`:**
   - `q(z) = z + 770 z² + 1014275 z³ + 1703916750 z⁴ + O(z⁵)` (all integer coefficients!),
   - `z(q) = q - 770 q² + 171525 q³ - 81623000 q⁴ + O(q⁵)` (all integer coefficients!),
   - verified exact truncated series identities `f₀ · g ≡ f₁ (mod z⁴)`,
     `q'(z) ≡ ...` / `exp(g) ≡ q/z (mod z⁴)`, and `q(z(u)) ≡ u (mod u⁵)`.
4. **Honest non-integrality check for `g(z) = f₁/f₀` at `z³`:**
   the coefficient of `z³` in `f₁ / f₀` is `3225308000 / 3`, which is **not** an integer,
   even though `exp(f₁/f₀)` clears the denominator `3` to yield the integer `1703916750`!

Not formalized: all-orders integrality of `q(z)` / `z(q)`, GKZ `D`-modules, or the
non-GKZ counterexample question asked in the post.

Credit: @yhay81
-/

namespace OMA.S_mo_270498

/-- `n`-th fundamental period coefficient `(5n)! / (n!)⁵` of the mirror quintic. -/
def quinticF0 (n : ℕ) : ℚ :=
  ((5 * n).factorial : ℚ) / (n.factorial : ℚ) ^ 5

/-- Harmonic number `H_m = ∑_{j=1}^m 1/j`. -/
def harm (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 m, (1 : ℚ) / (j : ℚ)

/-- `n`-th logarithmic period coefficient `(5n)! / (n!)⁵ · 5 (H_{5n} - H_n)`. -/
def quinticF1 (n : ℕ) : ℚ :=
  quinticF0 n * 5 * (harm (5 * n) - harm n)

theorem main : ∀ (n : ℕ), ((n.factorial ^ 5) ∣ (5 * n).factorial) ∧ (quinticF0 0 = 1 ∧ quinticF0 1 = 120 ∧ quinticF0 2 = 113400 ∧ quinticF0 3 = 168168000) ∧ (quinticF1 0 = 0 ∧ quinticF1 1 = 770 ∧ quinticF1 2 = 810225 ∧ quinticF1 3 = (3745679000 : ℚ) / 3) ∧ (let g1 : ℚ := 770; let g2 : ℚ := 717825; let g3 : ℚ := (3225308000 : ℚ) / 3; quinticF0 0 * g1 + quinticF0 1 * 0 = quinticF1 1 ∧ quinticF0 0 * g2 + quinticF0 1 * g1 = quinticF1 2 ∧ quinticF0 0 * g3 + quinticF0 1 * g2 + quinticF0 2 * g1 = quinticF1 3 ∧ ¬ ∃ m : ℤ, (m : ℚ) = g3) ∧ (let g1 : ℚ := 770; let g2 : ℚ := 717825; let g3 : ℚ := (3225308000 : ℚ) / 3; let e0 : ℚ := 1; let e1 : ℚ := 770; let e2 : ℚ := 1014275; let e3 : ℚ := 1703916750; e1 = g1 * e0 ∧ 2 * e2 = g1 * e1 + 2 * g2 * e0 ∧ 3 * e3 = g1 * e2 + 2 * g2 * e1 + 3 * g3 * e0) ∧ (let q : Polynomial ℚ := Polynomial.X + Polynomial.C 770 * Polynomial.X ^ 2 + Polynomial.C 1014275 * Polynomial.X ^ 3 + Polynomial.C 1703916750 * Polynomial.X ^ 4; let z : Polynomial ℚ := Polynomial.X - Polynomial.C 770 * Polynomial.X ^ 2 + Polynomial.C 171525 * Polynomial.X ^ 3 - Polynomial.C 81623000 * Polynomial.X ^ 4; ∀ d : ℕ, 1 ≤ d → d ≤ 4 → (q.comp z).coeff d = if d = 1 then 1 else 0) := by sorry

end OMA.S_mo_270498
