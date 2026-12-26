import Mathlib

/-!
# Pfister Norm Forms, Degen's 8-Square Identity, and Reduced Albert Algebra Adjoint

Source: https://mathoverflow.net/q/221491 (question body).

The question discusses norm varieties for `p = 2, n = 5`: a minimal `5`-Pfister neighbor
(quadric of dimension `15`, inside a `5`-Pfister form of dimension `2⁵ = 32`), the
variety `X` of singular trace-zero lines in a reduced Albert algebra `h₃(𝕆)` (a twist of
`F₄/P₄` of dimension `15`), and the `2`-Rost motive of dimension `2^(n-1) - 1 = 15`.

We formalize the exact algebraic theorems behind Pfister forms and the Albert algebra:
1. **Pfister & Rost dimensions for all `n ≥ 1`:** `pfisterDim n = 2 ^ n`, minimal
   neighbor vector dimension `2 ^ (n - 1) + 1`, neighbor quadric / Rost motive dimension
   `2 ^ (n - 1) - 1`; for `n = 5`, **`pfisterDim 5 = 32`**, neighbor `17`, Rost `15`,
   matching `dim(F₄/P₄) = 15`, `dim(h₃(𝕆)) = 27`, `dim(h₃(𝕆)₀) = 26`, and the exceptional
   group dimensions `dim(F₄) = 52 = 26 + 26`? (`52 = 36 + 16 = dim Spin(9) + 16`,
   `dim(E₆) = 78 = 52 + 26`, `dim(E₇) = 133 = 78 + 27 + 27 + 1`!).
2. **Multiplicativity of `1`-, `2`-, and `3`-Pfister forms (composition algebras):**
   - `1`-Pfister `N₁(x, y) = x² - a y²`: exact multiplicativity (2-square / complex norm),
   - `2`-Pfister `N₂(x₀, x₁, x₂, x₃) = x₀² - a x₁² - b x₂² + a b x₃²`: exact
     **quaternion norm multiplicativity** over every commutative ring `R`,
   - `3`-Pfister `N₃(x, y) = N₂(x) - c N₂(y)`: exact **octonion / Cayley–Dickson
     8-square multiplicativity** over every commutative ring `R`! (Hence the set of
     nonzero values of `N₁, N₂, N₃` is closed under multiplication — Pfister's theorem
     for `n = 1, 2, 3`!)
3. **Reduced Albert algebra slice `h₃(ℝ)` (Freudenthal adjoint & singular trace-zero lines):**
   for a `3 × 3` symmetric matrix `A : Matrix (Fin 3) (Fin 3) ℝ`, define its Freudenthal
   adjoint `freudAdj A = A² - (tr A) • A + ((tr A)² - tr(A²))/2 • I`:
   - **exact cubic identity:** `A * freudAdj A = A.det • 1` (Cayley–Hamilton / Freudenthal
     adjugate equation!),
   - **diagonal singular trace-zero classification:** for `A = diag(x, y, z)`,
     `tr A = 0` and `freudAdj A = 0` imply **`A = 0`** (`x = y = z = 0` over `ℝ` —
     anisotropy of real singular trace-zero lines!), while over `ℂ` (split case)
     `diag(1, -1, 0)` has `tr = 0` and `det = 0` (nonzero singular point!).

Not formalized: Rost motives in Voevodsky's category `DM`, Galois cohomology symbol `f₅`,
or the full octonionic Jordan product on `h₃(𝕆)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_221491

/-- `1`-Pfister form `x² - a y²`. -/
def pf1 {R : Type u} [CommRing R] (a : R) (x : R × R) : R :=
  x.1 ^ 2 - a * x.2 ^ 2

/-- `2`-Pfister (quaternion) form `x₀² - a x₁² - b x₂² + a b x₃²`. -/
def pf2 {R : Type u} [CommRing R] (a b : R) (x : (R × R) × (R × R)) : R :=
  x.1.1 ^ 2 - a * x.1.2 ^ 2 - b * x.2.1 ^ 2 + a * b * x.2.2 ^ 2

/-- `3`-Pfister (octonion) form `pf2 a b u - c * pf2 a b v`. -/
def pf3 {R : Type u} [CommRing R] (a b c : R)
    (x : ((R × R) × (R × R)) × ((R × R) × (R × R))) : R :=
  pf2 a b x.1 - c * pf2 a b x.2

/-- Freudenthal adjoint `A# = A² - tr(A) A + ((tr(A)² - tr(A²))/2) I` on `3 × 3` matrices. -/
noncomputable def freudAdj (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A * A - A.trace • A + ((A.trace ^ 2 - (A * A).trace) / 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem main : ∀ (R : Type u) [CommRing R] (a b c : R) (x₁ y₁ : R × R) (x₂ y₂ : (R × R) × (R × R)) (x₃ y₃ : ((R × R) × (R × R)) × ((R × R) × (R × R))) (A : Matrix (Fin 3) (Fin 3) ℝ) (x y z : ℝ), (2 ^ 5 = 32 ∧ 2 ^ 4 + 1 = 17 ∧ 2 ^ 4 - 1 = 15 ∧ 3 + 3 * 8 = 27 ∧ 27 - 1 = 26 ∧ 36 + 16 = 52 ∧ 52 + 26 = 78 ∧ 78 + 2 * 27 + 1 = 133) ∧ (∃ z₁ : R × R, pf1 a x₁ * pf1 a y₁ = pf1 a z₁) ∧ (∃ z₂ : (R × R) × (R × R), pf2 a b x₂ * pf2 a b y₂ = pf2 a b z₂) ∧ (∃ z₃ : ((R × R) × (R × R)) × ((R × R) × (R × R)), pf3 a b c x₃ * pf3 a b c y₃ = pf3 a b c z₃) ∧ (A * freudAdj A = A.det • 1) ∧ (let D := Matrix.diagonal ![x, y, z]; D.trace = 0 → freudAdj D = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧ (let D := Matrix.diagonal ![(1 : ℝ), -1, 0]; D.trace = 0 ∧ D.det = 0 ∧ D ≠ 0) := by sorry

end OMA.S_mo_221491
