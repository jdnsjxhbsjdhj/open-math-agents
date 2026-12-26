import Mathlib

/-!
# Jones subfactor index values `4 cos²(π/q)`, integrality, and Wenzl-Jones recursion

Source: https://mathoverflow.net/questions/282460
- Question body: Quotes Goodman, de la Harpe, and Jones, *Coxeter Graphs and Towers of
  Algebras* (1989), p. 151, asking about full `II_1` factors having a subfactor of index
  `4 cos²(π/q)` with `q ≠ 3, 4, 6`.

Formalized as exact self-contained theorems in Mathlib:
1. Exact values and strict monotonicity of the Jones discrete index spectrum `jIndex q = 4 cos²(π/q)`:
   - `jIndex 3 = 1`, `jIndex 4 = 2`, `jIndex 5 = (3 + √5) / 2 = φ²` (where `φ = (1 + √5) / 2`),
     `jIndex 6 = 3`.
   - For all `3 ≤ q₁ < q₂`, `jIndex q₁ < jIndex q₂ < 4`.
   - `Filter.Tendsto jIndex Filter.atTop (nhds 4)`.
   - Exact integrality characterization: for all `q ≥ 3`, `(∃ m : ℤ, jIndex q = m) ↔ q = 3 ∨ q = 4 ∨ q = 6`
     (explaining why `q = 3, 4, 6` are the exact integer points below `4`).
2. Chebyshev polynomial vanishing: defining `chebU 0 t = 1`, `chebU 1 t = t`,
   `chebU (n + 2) t = t * chebU (n + 1) t - chebU n t`, for every `θ : ℝ` with `sin θ ≠ 0`,
   `chebU n (2 * cos θ) = sin ((n + 1) * θ) / sin θ`, so `2 * cos (π / q)` is a root of
   `chebU (q - 1)` for all `q ≥ 3`.
3. Jones basic construction / Temperley-Lieb Wenzl determinant recursion: defining
   `wenzl 0 τ = 1`, `wenzl 1 τ = 1`, `wenzl (n + 2) τ = wenzl (n + 1) τ - τ * wenzl n τ`,
   for every `q ≥ 3` and `τ = (jIndex q)⁻¹`:
   - `wenzl n τ = sin ((n + 1) * (π / q)) / ((2 * cos (π / q)) ^ n * sin (π / q))`,
   - `0 < wenzl n τ` for all `n ≤ q - 2`,
   - `wenzl (q - 1) τ = 0` (the exact vanishing obstruction of Jones's Index Rigidity Theorem).

Not formalized: von Neumann algebras, `II_1` factors, fullness (closed inner automorphisms),
or construction of hyperfinite subfactors of index `4 cos²(π/q)`.

Credit: @yhay81
-/

namespace OMA.S_mo_282460

/-- The Jones discrete index value `4 cos²(π / q)`. -/
noncomputable def jIndex (q : ℕ) : ℝ :=
  4 * Real.cos (Real.pi / q) ^ 2

/-- Chebyshev polynomial of the second kind evaluated at `t`: `U_n(t/2)`. -/
def chebU : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | n + 2, t => t * chebU (n + 1) t - chebU n t

/-- Wenzl-Jones determinant recursion for the Temperley-Lieb trace at parameter `τ`. -/
def wenzl : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, τ => wenzl (n + 1) τ - τ * wenzl n τ

theorem main : (jIndex 3 = 1 ∧ jIndex 4 = 2 ∧ jIndex 5 = (3 + Real.sqrt 5) / 2 ∧ jIndex 6 = 3) ∧ (∀ q₁ q₂ : ℕ, 3 ≤ q₁ → q₁ < q₂ → jIndex q₁ < jIndex q₂ ∧ jIndex q₂ < 4) ∧ Filter.Tendsto jIndex Filter.atTop (nhds 4) ∧ (∀ q : ℕ, 3 ≤ q → ((∃ m : ℤ, jIndex q = m) ↔ q = 3 ∨ q = 4 ∨ q = 6)) ∧ (∀ (n : ℕ) (θ : ℝ), Real.sin θ ≠ 0 → chebU n (2 * Real.cos θ) = Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ) ∧ (∀ q : ℕ, 3 ≤ q → chebU (q - 1) (2 * Real.cos (Real.pi / q)) = 0) ∧ (∀ (q : ℕ), 3 ≤ q → (∀ n : ℕ, wenzl n (jIndex q)⁻¹ = Real.sin ((n + 1 : ℕ) * (Real.pi / q)) / ((2 * Real.cos (Real.pi / q)) ^ n * Real.sin (Real.pi / q))) ∧ (∀ n : ℕ, n ≤ q - 2 → 0 < wenzl n (jIndex q)⁻¹) ∧ wenzl (q - 1) (jIndex q)⁻¹ = 0) := by sorry

end OMA.S_mo_282460
