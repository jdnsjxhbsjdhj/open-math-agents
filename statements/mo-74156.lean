import Mathlib

/-!
# Quantum Differential Equations of Type DN and Hypergeometric Pullbacks

Source: https://mathoverflow.net/q/74156 (question body).

The OP discusses Golyshev's hypergeometric pullback conjecture for the quantum `D`-module
of a Fano variety `X`, connecting it to hypergeometric differential equations `₂F₁` and
differential equations of type `DN` (such as the quantum differential operator of `ℙ^{n-1}`,
`L_n = (z d/dz)^n - z`, and its Fano period/I-function `I(z) = ∑_{k=0}^∞ z^k / (k!)^n`).

We formalize (rigorously in `ℚ`, `ℝ`, and formal coefficient sequences!):
1. **Exact quantum differential equation of `ℙ^{n-1}`:**
   defining the Euler-operator action `eulerOp u k = k * u k` on formal power series
   `u : ℕ → ℚ`, the `n`-fold iterate `eulerOp^[n] u k = k^n * u k`, and the exact
   `I`-function coefficients `I_n(k) = 1 / (k!)^n` satisfy:
   `((eulerOp)^[n] (I_n)) (k + 1) = (I_n) k` for **all** `n, k : ℕ`
   (i.e. `(z d/dz)^n I_n(z) = z I_n(z)` term-by-term to all orders!), and `eulerOp^[n] (I_n) 0 = 0`
   for all `n ≥ 1`!
2. **Exact pullback transformation under torus morphism `h_m(t) = t^m`:**
   for any smooth function `f : ℝ → ℝ` and `m : ℕ`, the logarithmic/Euler derivative
   `D_t(f(t^m)) = m * (D_z f)(t^m)` (`HasDerivAt`!), and the exact coefficient scaling
   `k^n` under `z = t^m` gives `(m * k)^n = m^n * k^n` (so `(D_t)^n I_n(t^m) = m^n t^m I_n(t^m)`).
3. **Exact Gauss hypergeometric `₂F₁(a, b; c; z)` differential equation:**
   for any parameters `a, b, c : ℚ` and any sequence `u : ℕ → ℚ` satisfying the Pochhammer
   recurrence `(k + 1)(c + k) u_{k+1} = (a + k)(b + k) u_k`, the coefficient of `z^k` in
   `z(1 - z) y'' + (c - (a + b + 1) z) y' - a b y` vanishes identically for **every** `k : ℕ`!
4. **Exact special case `F = ℙ¹` (`n = 2`):** `I_2(z) = ∑ z^k / (k!)²` satisfies the Bessel
   equation `z y'' + y' - y = 0` term-by-term (`(k+1)² u_{k+1} = u_k` for all `k : ℕ`).

Not formalized: Golyshev's full hypergeometric pullback conjecture for general Fano
varieties, quantum cohomology rings, or irregular `D`-module constituent classifications.

Credit: @yhay81
-/

namespace OMA.S_mo_74156

/-- Action of the Euler operator `D = z d/dz` on formal power-series coefficients. -/
def eulerOp (u : ℕ → ℚ) : ℕ → ℚ :=
  fun k => (k : ℚ) * u k

/-- Coefficient `1 / (k!)^n` of the `ℙ^{n-1}` quantum `I`-function. -/
def iFuncCoeff (n k : ℕ) : ℚ :=
  1 / ((k.factorial : ℚ) ^ n)

/-- Coefficient of `z^k` in `z(1 - z) y'' + (c - (a + b + 1) z) y' - a b y`. -/
def hyp2F1Op (a b c : ℚ) (u : ℕ → ℚ) (k : ℕ) : ℚ :=
  ((k + 1 : ℚ) * (k : ℚ) * u (k + 1) - (k : ℚ) * ((k : ℚ) - 1) * u k) +
  (c * (k + 1 : ℚ) * u (k + 1) - (a + b + 1) * (k : ℚ) * u k) -
  a * b * u k

theorem main : ∀ (n k m : ℕ) (a b c : ℚ) (u : ℕ → ℚ) (f : ℝ → ℝ) (f' t : ℝ), (eulerOp^[n] u k = (k : ℚ) ^ n * u k) ∧ (eulerOp^[n] (iFuncCoeff n) (k + 1) = iFuncCoeff n k) ∧ (1 ≤ n → eulerOp^[n] (iFuncCoeff n) 0 = 0) ∧ (HasDerivAt f f' (t ^ m) → t * deriv (fun s : ℝ => f (s ^ m)) t = (m : ℝ) * (t ^ m * f')) ∧ ((∀ j : ℕ, ((j + 1 : ℚ) * (c + (j : ℚ))) * u (j + 1) = (a + (j : ℚ)) * (b + (j : ℚ)) * u j) → hyp2F1Op a b c u k = 0) ∧ (((k + 1 : ℚ) * (k : ℚ) * iFuncCoeff 2 (k + 1) + (k + 1 : ℚ) * iFuncCoeff 2 (k + 1) - iFuncCoeff 2 k) = 0) := by sorry

end OMA.S_mo_74156
