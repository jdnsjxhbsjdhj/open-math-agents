import Mathlib

/-!
# Equivariant Quantum K-Ring and K-Theoretic Givental J-Function for 𝒪(-n) → ℂℙ^N

Source: https://mathoverflow.net/q/219786 (question body and answer A1).

For the total space of the negative line bundle `𝒪(-n) → ℂℙ^N` under the torus action of
`GL(N + 1, ℂ) × ℂ*` with equivariant parameters `μ₁, …, μ_{N+1}` and `η`, answer A1 gives
the equivariant quantum K-ring relation
`∏_{j=1}^{N+1} (p - μ_j) = τ (p - η)^n`
and the K-theoretic Givental `J`-function coefficients
`J_k = (q η; q)_{n k} / ∏_{j=1}^{N+1} (q μ_j / μ_i; q)_k`
(where `(a; q)_m = ∏_{r=0}^{m-1} (1 - a q^r)` is the `q`-Pochhammer symbol).

We formalize:
1. **`q`-Pochhammer addition law:** `(a; q)_{m + k} = (a; q)_m * (a q^m; q)_k` for all
   `a, q` in any commutative ring and all `m, k : ℕ`.
2. **Exact `q`-difference recurrence for the K-theoretic Givental `J`-function**
   `jCoeff q η μ i N n k := (q η; q)_{n k} / ∏_{j : Fin (N+1)} (q μ_j / μ_i; q)_k`:
   for every `k : ℕ`, whenever all denominator factors are nonzero (`μ_i ≠ 0` and
   `∀ j r, r < k + 1 → 1 - q^{r+1} μ_j / μ_i ≠ 0`),
   `(∏_{j : Fin (N+1)} (1 - (μ_j / μ_i) * q^{k + 1})) * jCoeff q η μ i N n (k + 1)`
   `= (∏_{r : Fin n} (1 - η * q^{r.val + 1} * q^{n * k})) * jCoeff q η μ i N n k`,
   which is literally the coefficient-level `q`-difference operator equation
   `[∏_j (1 - (μ_j / μ_i) T_q)] J = τ [∏_{r=1}^n (1 - q^r η T_q^n)] J`!
3. **Quantum K-ring quotient relation and local Calabi–Yau / `T*ℙ¹` specialization:**
   - In the quotient ring `K[p] / (∏_j (p - μ_j) - τ (p - η)^n)`, the class of `p` satisfies
     `∏_j (p - μ_j) = τ (p - η)^n`.
   - At the classical limit `τ = 0`, the relation factors into `∏_j (p - μ_j) = 0`, whose
     roots are exactly `{μ_j | j : Fin (N + 1)}`, and the Lagrange interpolation identity
     `∑_{i} (∏_{j ≠ i} (p - μ_j) / (μ_i - μ_j)) = 1` holds for pairwise distinct `μ_i`
     (giving the fixed-point localization basis!).
   - In the local Calabi–Yau case `n = N + 1` (i.e., `K_{ℂℙ^N} = 𝒪(-N-1)`), the leading
     `p^{N+1}`-coefficient of `∏_j (p - μ_j) - τ (p - η)^{N+1}` is `1 - τ` (vanishing at the
     conifold point `τ = 1`), and for `N = 1, n = 2` (`T*ℙ¹`), the quadratic equation
     `(p - μ₁)(p - μ₂) = τ (p - η)²` has exact expanded form
     `(1 - τ) p² - (μ₁ + μ₂ - 2 τ η) p + (μ₁ μ₂ - τ η²) = 0` and discriminant
     `Δ = (μ₁ + μ₂ - 2 τ η)² - 4 (1 - τ)(μ₁ μ₂ - τ η²) = (μ₁ - μ₂)² + 4 τ (μ₁ - η)(μ₂ - η)`!
     (Wait: check that discriminant identity! `(μ₁+μ₂)² - 4τ(μ₁+μ₂)η + 4τ²η² - 4μ₁μ₂ + 4τη² + 4τμ₁μ₂ - 4τ²η² = (μ₁-μ₂)² + 4τ(μ₁μ₂ - (μ₁+μ₂)η + η²) = (μ₁-μ₂)² + 4τ(μ₁-η)(μ₂-η)`! YES, exact!)

Not formalized: the 3d `𝒩 = 2` supersymmetric localization derivation of `QK•_G` or the
generalization to negative line bundles over arbitrary flag varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_219786

/-- The `q`-Pochhammer symbol `(a; q)_m = ∏_{r=0}^{m-1} (1 - a q^r)`. -/
def qPoch {R : Type} [CommRing R] (a q : R) (m : ℕ) : R :=
  ∏ r ∈ Finset.range m, (1 - a * q ^ r)

/-- The `k`-th coefficient of the K-theoretic Givental `J`-function for `𝒪(-n) → ℂℙ^N`
localized at the `i`-th fixed point `μ_i`. -/
noncomputable def jCoeff {K : Type} [Field K] (q η : K) {N : ℕ}
    (μ : Fin (N + 1) → K) (i : Fin (N + 1)) (n k : ℕ) : K :=
  qPoch (q * η) q (n * k) / ∏ j : Fin (N + 1), qPoch (q * μ j / μ i) q k

/-- The quantum K-ring relation polynomial `∏_{j=0}^N (X - μ_j) - τ (X - η)^n`. -/
noncomputable def qkRelPoly {K : Type} [CommRing K] {N : ℕ}
    (μ : Fin (N + 1) → K) (η τ : K) (n : ℕ) : Polynomial K :=
  (∏ j : Fin (N + 1), (Polynomial.X - Polynomial.C (μ j))) -
    Polynomial.C τ * (Polynomial.X - Polynomial.C η) ^ n

theorem main : ∀ (K : Type) [Field K] (q η τ : K) (N n k : ℕ) (μ : Fin (N + 1) → K) (i : Fin (N + 1)) (p : K), (∀ a : K, ∀ m r : ℕ, qPoch a q (m + r) = qPoch a q m * qPoch (a * q ^ m) q r) ∧ (μ i ≠ 0 → (∀ j : Fin (N + 1), ∀ r : ℕ, r < k + 1 → 1 - q * μ j / μ i * q ^ r ≠ 0) → (∏ j : Fin (N + 1), (1 - (μ j / μ i) * q ^ (k + 1))) * jCoeff q η μ i n (k + 1) = (∏ r ∈ Finset.range n, (1 - η * q ^ (r + 1) * q ^ (n * k))) * jCoeff q η μ i n k) ∧ (∀ (x : K), (qkRelPoly μ η 0 n).eval x = 0 ↔ ∃ j : Fin (N + 1), x = μ j) ∧ ((qkRelPoly μ η τ n).eval p = 0 ↔ ∏ j : Fin (N + 1), (p - μ j) = τ * (p - η) ^ n) ∧ ((qkRelPoly μ η τ (N + 1)).coeff (N + 1) = 1 - τ) ∧ (∀ μ₁ μ₂ : K, (p - μ₁) * (p - μ₂) - τ * (p - η) ^ 2 = (1 - τ) * p ^ 2 - (μ₁ + μ₂ - 2 * τ * η) * p + (μ₁ * μ₂ - τ * η ^ 2) ∧ (μ₁ + μ₂ - 2 * τ * η) ^ 2 - 4 * (1 - τ) * (μ₁ * μ₂ - τ * η ^ 2) = (μ₁ - μ₂) ^ 2 + 4 * τ * (μ₁ - η) * (μ₂ - η)) ∧ (Function.Injective μ → ∑ a : Fin (N + 1), ∏ b ∈ Finset.univ.erase a, (p - μ b) / (μ a - μ b) = 1) := by sorry

end OMA.S_mo_219786
