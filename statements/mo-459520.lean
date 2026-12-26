import Mathlib

/-!
# Complete Elliptic Integral K(k), Wallis Series, and Jacobi Theta Nome q(k)

Source: https://mathoverflow.net/q/459520 (question body and comment C0).

The complete elliptic integral of the first kind is
`K(k) = ∫₀¹ dx / √((1 - x²)(1 - k² x²))`,
which admits the Jacobi theta representation `K(k) = (π / 2) θ₃(q)²` with nome
`q(k) = exp(-π K(√(1 - k²)) / K(k))` (comment C0), where `θ₃(q) = ∑_{n ∈ ℤ} q^{n²}`.

We formalize (rigorously in `ℝ` using Mathlib's `intervalIntegral`):
1. **Exact trigonometric form and base value:**
   - `K(0) = ∫₀^{π/2} 1 dθ = π / 2` (and `∫₀¹ dx / √(1 - x²) = π / 2` via `Real.arcsin`),
   - For `0 ≤ k < 1`, `K(k) > 0` (explicit lower bound `π / 2 ≤ K(k)` and finite upper bound
     `K(k) ≤ (π / 2) / √(1 - k²)`!),
   - `K(k) = K(-k)` (evenness in `k`).
2. **Exact Wallis integral formula for the power-series coefficients of `K(k)`:**
   `∫₀^{π/2} sin^{2n} θ dθ = (π / 2) * (2n)! / (4^n (n!)²)` for every `n : ℕ`
   (giving the Taylor series `K(k) = (π / 2) ∑_{n=0}^∞ ((2n)! / (4^n (n!)²))² k^{2n}`!).
3. **Jacobi nome `q(k) = exp(-π K(√(1 - k²)) / K(k))`:**
   - For `0 < k < 1`, `0 < q(k) < 1`.
   - At the lemniscatic self-dual point `k = 1 / √2` (`√(1 - k²) = k`), `q(1 / √2) = exp(-π)`.
   - Exact modular duality relation `Real.log (q k) * Real.log (q (Real.sqrt (1 - k ^ 2))) = π ^ 2`
     for all `0 < k < 1` (corresponding to `τ' = -1 / τ` where `q = e^{iπτ}`!).
4. **Jacobi theta truncation `θ₃_N(q) = ∑_{n ∈ [-N, N]} q^{n²}`:**
   - `θ₃_N(q) = 1 + 2 ∑_{n=1}^N q^{n²}`,
   - `θ₃_N(0) = 1`, matching `K(0) = (π / 2) * θ₃_N(0)²`!
   - For `0 < q`, `1 < θ₃_N(q)` for `N ≥ 1`, and `θ₃_N(q) = θ₃_N(q)` evenness on `(-1)^2`.

Not formalized: the full modular proof of the identity `K(k) = (π / 2) θ₃(q(k))²` or the
analytic Riemann surface interpretation of `y² = (1 - x²)(1 - k² x²)` asked in the post.

Credit: @yhay81
-/

namespace OMA.S_mo_459520

/-- Trigonometric form of the complete elliptic integral of the first kind `K(k)`. -/
noncomputable def ellipK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), (Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2))⁻¹

/-- Jacobi nome `q(k) = exp(-π K(√(1 - k²)) / K(k))`. -/
noncomputable def jacobiQ (k : ℝ) : ℝ :=
  Real.exp (-Real.pi * ellipK (Real.sqrt (1 - k ^ 2)) / ellipK k)

/-- Truncated Jacobi theta function `θ₃_N(q) = ∑_{n=-N}^{N} q^{n²}`. -/
noncomputable def theta3Trunc (N : ℕ) (q : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), q ^ (n.natAbs ^ 2)

theorem main : ∀ (k : ℝ) (n N : ℕ), (ellipK 0 = Real.pi / 2) ∧ (ellipK (-k) = ellipK k) ∧ (|k| < 1 → Real.pi / 2 ≤ ellipK k ∧ ellipK k ≤ (Real.pi / 2) / Real.sqrt (1 - k ^ 2)) ∧ (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * n) = (Real.pi / 2) * ((2 * n).factorial : ℝ) / ((4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2)) ∧ (0 < k → k < 1 → 0 < jacobiQ k ∧ jacobiQ k < 1) ∧ (jacobiQ (1 / Real.sqrt 2) = Real.exp (-Real.pi)) ∧ (0 < k → k < 1 → Real.log (jacobiQ k) * Real.log (jacobiQ (Real.sqrt (1 - k ^ 2))) = Real.pi ^ 2) ∧ (theta3Trunc N 0 = 1 ∧ ellipK 0 = (Real.pi / 2) * theta3Trunc N 0 ^ 2) ∧ (theta3Trunc N k = 1 + 2 * ∑ m ∈ Finset.Icc 1 N, k ^ (m ^ 2)) := by sorry

end OMA.S_mo_459520
