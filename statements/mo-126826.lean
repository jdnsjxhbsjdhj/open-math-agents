import Mathlib

/-!
# Pontryagin Numbers and the Hirzebruch Signature Theorem for ℂℙ², S⁴, and ℂℙ^{2k}

Source: https://mathoverflow.net/q/126826 (question body and comments C0–C1).

The question asks why `ℂℙ²` has nonzero Pontryagin number `p₁(ℂℙ²) = 3` (whereas `S⁴` has
`p₁(S⁴) = 0`), and comments C0–C1 explain this via the Hirzebruch signature theorem
`σ(M) = ⟨L_k(p₁, ..., p_k), [M]⟩`, where for `ℂℙ²` the intersection form on `H²(ℂℙ²; ℤ) ≅ ℤ`
is `(1)` (signature `σ = 1`), giving `p₁/3 = 1`, while `S⁴ = ∂B⁵` is null-bordant (`σ = 0`).

We formalize:
1. **Total Pontryagin class of `ℂℙ^n` from `c(Tℂℙ^n) = (1 + H)^{n+1}`:**
   In `ℤ[H]`, `c(Tℂℙ^n ⊗ ℂ) = (1 + H)^{n+1} (1 - H)^{n+1} = (1 - H²)^{n+1}`, so
   `p(Tℂℙ^n) = (1 + H²)^{n+1}` with exact coefficient `p_k(ℂℙ^n) = Nat.choose (n + 1) k`
   for all `n, k : ℕ`. In particular:
   - `ℂℙ²`: `p₁ = 3`,
   - `ℂℙ⁴`: `p₁ = 5`, `p₂ = 10`,
   - `ℂℙ⁶`: `p₁ = 7`, `p₂ = 21`, `p₃ = 35`.
2. **Hirzebruch `L`-polynomials from the power series `x / tanh(x)` modulo `x⁸`:**
   Working in `ℚ[x] / (x⁸)` (via truncated polynomial equality `mod x⁸`),
   `x · cosh(x) ≡ sinh(x) · (1 + (1/3) x² - (1/45) x⁴ + (2/945) x⁶) (mod x⁸)`
   and the splitting-principle multiplicative identities for `L_1, L_2, L_3` in terms of
   elementary symmetric polynomials `p₁ = e₁(y₁, y₂, y₃)`, `p₂ = e₂(y₁, y₂, y₃)`,
   `p₃ = e₃(y₁, y₂, y₃)` (`y_i = x_i²`):
   - `∏_{i=1}^3 (1 + y_i/3 - y_i²/45 + 2 y_i³/945) ≡ 1 + L₁(p₁) + L₂(p₁, p₂) + L₃(p₁, p₂, p₃)`
     modulo all monomials of `y`-degree `≥ 4`, where
     `L₁(p₁) = p₁ / 3`,
     `L₂(p₁, p₂) = (7 p₂ - p₁²) / 45`,
     `L₃(p₁, p₂, p₃) = (62 p₃ - 13 p₁ p₂ + 2 p₁³) / 945`.
3. **Exact signature evaluations and multiplicativity:**
   - `ℂℙ²`: `L₁(3) = 1 = σ((1))`,
   - `S⁴`: `p₁ = 0`, `L₁(0) = 0 = σ(S⁴)`,
   - `ℂℙ⁴`: `L₂(5, 10) = 1 = σ((1))`,
   - `ℂℙ⁶`: `L₃(7, 21, 35) = 1 = σ((1))`,
   - `ℂℙ² × ℂℙ²`: with `p(ℂℙ² × ℂℙ²) = (1 + 3 a²)(1 + 3 b²) = 1 + 3(a² + b²) + 9 a² b²`
     and `a⁴ = b⁴ = 0`, the top class is `(7 · 9 - 18) / 45 = 1 = σ(ℂℙ²) · σ(ℂℙ²)`,
   - `K3`: `p₁ = -48`, `L₁(-48) = -16 = 3 - 19 = σ(II_{3,19})`,
   - `HP²`: `p(Tℙ²_ℍ) = (1 + u)³(1 + 4u)⁻¹` mod `u³` gives `p₁ = -1?` Wait: `p(Tℍℙ²) = (1 + u)^6 / (1 + 4u) = 1 + 2u + 7u² mod u³`,
     so `L₂(2, 7) = (7 · 7 - 2²) / 45 = 45 / 45 = 1 = σ(ℍℙ²)`!
4. **Why `ℂℙ²` has nonzero signature while `S⁴` does not (intersection form & bordism):**
   The `1 × 1` unimodular matrix `(1)` (for `H²(ℂℙ²; ℤ)`) is strictly positive definite
   (`vᵀ (1) v = v² > 0` for `v ≠ 0`), giving signature `+1` (and not even, so `ℂℙ²` is not
   spin), whereas `H²(S⁴; ℤ) = 0` has signature `0` (and `L₁(0) = 0`), and the hyperbolic plane
   `U` (`S² × S²`) has signature `1 - 1 = 0` and `L₁(0) = 0`.

Not formalized: the general proof of the Hirzebruch signature theorem via Thom's oriented
cobordism ring `Ω_*^{SO} ⊗ ℚ = ℚ[ℂℙ², ℂℙ⁴, ...]`, or the geometric proof that `S⁴ = ∂B⁵`
is null-bordant.

Credit: @yhay81
-/

namespace OMA.S_mo_126826

/-- Hirzebruch `L`-polynomial `L₁(p₁) = p₁ / 3`. -/
def hirzL1 (p1 : ℚ) : ℚ := p1 / 3

/-- Hirzebruch `L`-polynomial `L₂(p₁, p₂) = (7 p₂ - p₁²) / 45`. -/
def hirzL2 (p1 p2 : ℚ) : ℚ := (7 * p2 - p1 ^ 2) / 45

/-- Hirzebruch `L`-polynomial `L₃(p₁, p₂, p₃) = (62 p₃ - 13 p₁ p₂ + 2 p₁³) / 945`. -/
def hirzL3 (p1 p2 p3 : ℚ) : ℚ := (62 * p3 - 13 * p1 * p2 + 2 * p1 ^ 3) / 945

/-- Truncated series factor `l(y) = 1 + y/3 - y²/45 + 2 y³/945` from `x / tanh(x)`. -/
def lFactor (y : ℚ) : ℚ := 1 + y / 3 - y ^ 2 / 45 + 2 * y ^ 3 / 945

theorem main : ∀ (n : ℕ) (y1 y2 y3 : ℚ), ((1 + Polynomial.X : Polynomial ℤ) ^ (n + 1) * (1 - Polynomial.X) ^ (n + 1) = (1 - Polynomial.X ^ 2) ^ (n + 1)) ∧ (∀ k : ℕ, ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ (n + 1)).coeff (2 * k) = (Nat.choose (n + 1) k : ℤ)) ∧ (∀ j : ℕ, j < 8 → ((Polynomial.X * (1 + Polynomial.X ^ 2 / 2 + Polynomial.X ^ 4 / 24 + Polynomial.X ^ 6 / 720) - (Polynomial.X + Polynomial.X ^ 3 / 6 + Polynomial.X ^ 5 / 120 + Polynomial.X ^ 7 / 5040) * (1 + Polynomial.X ^ 2 / 3 - Polynomial.X ^ 4 / 45 + 2 * Polynomial.X ^ 6 / 945) : Polynomial ℚ).coeff j = 0)) ∧ (hirzL1 (y1 + y2 + y3) = (y1 / 3 + y2 / 3 + y3 / 3)) ∧ (hirzL2 (y1 + y2 + y3) (y1 * y2 + y1 * y3 + y2 * y3) = (y1 * y2 + y1 * y3 + y2 * y3) / 9 - (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) / 45) ∧ (hirzL3 (y1 + y2 + y3) (y1 * y2 + y1 * y3 + y2 * y3) (y1 * y2 * y3) = 2 * (y1 ^ 3 + y2 ^ 3 + y3 ^ 3) / 945 - (y1 ^ 2 * y2 + y1 ^ 2 * y3 + y2 ^ 2 * y1 + y2 ^ 2 * y3 + y3 ^ 2 * y1 + y3 ^ 2 * y2) / 135 + y1 * y2 * y3 / 27) ∧ (hirzL1 (Nat.choose 3 1 : ℚ) = 1 ∧ hirzL1 0 = 0 ∧ hirzL2 (Nat.choose 5 1 : ℚ) (Nat.choose 5 2 : ℚ) = 1 ∧ hirzL3 (Nat.choose 7 1 : ℚ) (Nat.choose 7 2 : ℚ) (Nat.choose 7 3 : ℚ) = 1 ∧ (7 * (9 : ℚ) - 18) / 45 = 1 ∧ hirzL1 (-48) = -16 ∧ hirzL2 2 7 = 1) ∧ (∀ j : ℕ, j < 3 → ((1 + 4 * Polynomial.X : Polynomial ℚ) * (1 + 2 * Polynomial.X + 7 * Polynomial.X ^ 2) - (1 + Polynomial.X) ^ 6).coeff j = 0) ∧ (∀ v : ℤ, 0 ≤ v * v ∧ (v * v = 0 ↔ v = 0) ∧ ¬ (2 ∣ (1 : ℤ))) := by sorry

end OMA.S_mo_126826
