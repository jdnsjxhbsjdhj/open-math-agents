import Mathlib

/-!
# Todd Class, A-Roof Genus, and L-Genus Relations for Crepant Birational Maps

Source: https://mathoverflow.net/q/306279 (question body, comment C3).

The question asks about the invariance of the A-hat genus under crepant birational maps,
starting from the Hirzebruch multiplicative-sequence identity `Td(Y) = e^{c_1 / 2} Ahat(Y)`
(which immediately implies `Td(Y) = Ahat(Y)` when `c_1(Y) = 0`), the expression of `Ahat(Y)`
in Pontryagin classes (even powers of Chern roots), and the comparison with Hirzebruch's
`L`-genus `x / tanh(x)`.

We formalize over `ℚ`:
1. Truncated formal power series through degree 8 for `exp(a x)`, `Td(x) = x / (1 - e^{-x})`,
   `Ahat(x) = (x / 2) / sinh(x / 2)`, and `L(x) = x / tanh(x)`, proving their exact defining
   inverse identities modulo `x^9`:
   - `Td(x) * ((1 - e^{-x}) / x) = 1`
   - `Ahat(x) * (sinh(x/2) / (x/2)) = 1`
   - `L(x) * (tanh(x) / x) = 1` (equivalently `L(x) * sinh(x) = x * cosh(x)`).
2. The exact multiplicative relation `Td(x) = exp(x / 2) * Ahat(x)` modulo `x^9`, and evenness
   of `Ahat` and `L` (all odd coefficients vanish).
3. Exact low-degree coefficients of `Td`, `Ahat`, and `L` through degree 6 (matching
   Hirzebruch's Bernoulli formulas `Ahat_0 = 1, Ahat_2 = -1/24, Ahat_4 = 7/5760,
   Ahat_6 = -31/967680` and `L_0 = 1, L_2 = 1/3, L_4 = -1/45, L_6 = 2/945`).
4. Splitting-principle identities for products of 2, 3, and 4 Chern roots `(x_i)` with
   `c_k = e_k(x_i)` and `p_k = e_k(x_i^2)`:
   - In dim 2: `Td_2 = (c_1^2 + c_2) / 12`, `Ahat_2 = -p_1 / 24`, `Td_2 = Ahat_2 + c_1^2 / 8`.
   - In dim 3: `Td_3 = c_1 c_2 / 24`, and `c_1 = 0` implies `Td_2 = Ahat_2` and `Td_3 = 0 = Ahat_3`.
   - In dim 4 (Calabi-Yau `c_1 = 0`): `p_1 = -2 c_2`, `p_2 = c_2^2 + 2 c_4`,
     `Td_4 = (3 c_2^2 - c_4) / 720 = (7 p_1^2 - 4 p_2) / 5760 = Ahat_4`.
   - Hirzebruch signature `L_1 = p_1 / 3`, `L_2 = (7 p_2 - p_1^2) / 45`, and the degree-2 ratio
     `L_1 = -8 Ahat_1` (while `L_2` is not `-8 Ahat_2` in general).

Not formalized: birational invariance of Todd numbers, Novikov's theorem on topological
invariance of Pontryagin numbers, or the Atiyah-Singer index theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_306279

/-- Truncated formal power series multiplication over `ℚ` in degree `k`. -/
def mulCoeff (f g : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k + 1), f i * g (k - i)

/-- Coefficient `k` of `exp(a x)`. -/
def expS (a : ℚ) (k : ℕ) : ℚ :=
  a ^ k / (Nat.factorial k : ℚ)

/-- Coefficient `k` of `(1 - exp(-x)) / x = ∑_{j≥0} (-1)^j x^j / (j+1)!`. -/
def tdDen (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k / (Nat.factorial (k + 1) : ℚ)

/-- Coefficient `k` of `sinh(x/2) / (x/2)`. -/
def ahatDen (k : ℕ) : ℚ :=
  if k % 2 = 0 then (1 / 2 : ℚ) ^ k / (Nat.factorial (k + 1) : ℚ) else 0

/-- Coefficient `k` of `sinh(x) / x`. -/
def sinhOverX (k : ℕ) : ℚ :=
  if k % 2 = 0 then 1 / (Nat.factorial (k + 1) : ℚ) else 0

/-- Coefficient `k` of `cosh(x)`. -/
def coshS (k : ℕ) : ℚ :=
  if k % 2 = 0 then 1 / (Nat.factorial k : ℚ) else 0

/-- Recursive inverse of a formal power series `d` with `d 0 = 1`. -/
def invS (d : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => -∑ i : Fin (n + 1), invS d i.val * d (n + 1 - i.val)
termination_by k => k
decreasing_by exact i.isLt

/-- Todd series `x / (1 - exp(-x))`. -/
def tdS : ℕ → ℚ := invS tdDen

/-- A-hat roof series `(x / 2) / sinh(x / 2)`. -/
def ahatS : ℕ → ℚ := invS ahatDen

/-- Hirzebruch L-series `x / tanh(x)`. -/
def lS (k : ℕ) : ℚ := mulCoeff coshS (invS sinhOverX) k

/-- Degree-`d` homogeneous part of `∏_{i} f(x_i)` for 2 variables. -/
def prod2 (f : ℕ → ℚ) (x y : ℚ) (d : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (d + 1), f i * f (d - i) * x ^ i * y ^ (d - i)

/-- Degree-`d` homogeneous part of `∏_{i} f(x_i)` for 3 variables. -/
def prod3 (f : ℕ → ℚ) (x y z : ℚ) (d : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (d + 1), f i * x ^ i * prod2 f y z (d - i)

/-- Degree-`d` homogeneous part of `∏_{i} f(x_i)` for 4 variables. -/
def prod4 (f : ℕ → ℚ) (w x y z : ℚ) (d : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (d + 1), f i * w ^ i * prod3 f x y z (d - i)

theorem main : (∀ k ≤ 8, mulCoeff tdS tdDen k = if k = 0 then 1 else 0) ∧ (∀ k ≤ 8, mulCoeff ahatS ahatDen k = if k = 0 then 1 else 0) ∧ (∀ k ≤ 8, mulCoeff lS sinhOverX k = coshS k) ∧ (∀ k ≤ 8, tdS k = mulCoeff (expS (1 / 2)) ahatS k) ∧ (∀ k ≤ 8, k % 2 = 1 → ahatS k = 0 ∧ lS k = 0) ∧ (tdS 0 = 1 ∧ tdS 1 = 1 / 2 ∧ tdS 2 = 1 / 12 ∧ tdS 3 = 0 ∧ tdS 4 = -1 / 720 ∧ tdS 5 = 0 ∧ tdS 6 = 1 / 30240) ∧ (ahatS 0 = 1 ∧ ahatS 2 = -1 / 24 ∧ ahatS 4 = 7 / 5760 ∧ ahatS 6 = -31 / 967680) ∧ (lS 0 = 1 ∧ lS 2 = 1 / 3 ∧ lS 4 = -1 / 45 ∧ lS 6 = 2 / 945) ∧ (∀ x y : ℚ, let c1 := x + y; let c2 := x * y; let p1 := x ^ 2 + y ^ 2; prod2 tdS x y 2 = (c1 ^ 2 + c2) / 12 ∧ prod2 ahatS x y 2 = -p1 / 24 ∧ prod2 tdS x y 2 = prod2 ahatS x y 2 + c1 ^ 2 / 8) ∧ (∀ x y z : ℚ, let c1 := x + y + z; let c2 := x * y + x * z + y * z; prod3 tdS x y z 3 = c1 * c2 / 24 ∧ (c1 = 0 → prod3 tdS x y z 2 = prod3 ahatS x y z 2 ∧ prod3 tdS x y z 3 = prod3 ahatS x y z 3)) ∧ (∀ w x y z : ℚ, let c1 := w + x + y + z; let c2 := w * x + w * y + w * z + x * y + x * z + y * z; let c4 := w * x * y * z; let p1 := w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2; let p2 := w ^ 2 * x ^ 2 + w ^ 2 * y ^ 2 + w ^ 2 * z ^ 2 + x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2; c1 = 0 → p1 = -2 * c2 ∧ p2 = c2 ^ 2 + 2 * c4 ∧ prod4 tdS w x y z 4 = (3 * c2 ^ 2 - c4) / 720 ∧ prod4 ahatS w x y z 4 = (7 * p1 ^ 2 - 4 * p2) / 5760 ∧ prod4 tdS w x y z 4 = prod4 ahatS w x y z 4) ∧ (∀ w x y z : ℚ, let p1 := w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2; let p2 := w ^ 2 * x ^ 2 + w ^ 2 * y ^ 2 + w ^ 2 * z ^ 2 + x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2; prod4 lS w x y z 2 = p1 / 3 ∧ prod4 lS w x y z 4 = (7 * p2 - p1 ^ 2) / 45 ∧ prod4 lS w x y z 2 = -8 * prod4 ahatS w x y z 2 ∧ ∃ a b c d : ℚ, prod4 lS a b c d 4 ≠ -8 * prod4 ahatS a b c d 4) := by sorry

end OMA.S_mo_306279
