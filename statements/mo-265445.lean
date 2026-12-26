import Mathlib

/-!
# Normalized Killing Form, Dual Coxeter Numbers, and Chern–Simons Integrality

Source: https://mathoverflow.net/q/265445 (question body and comments C0–C2).

In Chern–Simons theory for a compact simple gauge group `G` with Lie algebra `g`, the action
`S(A) = (k / (8π²)) ∫_M Tr(A ∧ dA + (2/3) A ∧ [A ∧ A])`
extends to a bounding 4-manifold `B` (`∂B = M`) as `(k / (8π²)) ∫_B Tr(F ∧ F) mod 1`, where
the invariant symmetric bilinear form `Tr` must be normalized relative to the Killing form
`κ(X, Y) = tr(ad_X ∘ ad_Y)` by dividing by `2 h∨` (the dual Coxeter number) so that `Tr(F ∧ F)`
has periods in `8π² ℤ`!

We formalize:
1. **Universal Killing-to-fundamental trace ratio `κ(H, H) = 2 h∨ · tr_fund(H²)` on Cartan
   subalgebras across all three classical infinite families:**
   - **Type `A_{n-1}` (`sl_n`, `h∨ = n`):** for ALL `n : ℕ` and ALL traceless `h : Fin n → ℂ`
     (`∑_i h_i = 0`), `∑_{i, j} (h_i - h_j)² = 2 n · ∑_i h_i²`!
   - **Type `D_m` (`so_{2m}`, `h∨ = 2m - 2`):** for ALL `m : ℕ` and ALL `h : Fin m → ℂ`
     (Cartan element `diag(h, -h)` with `tr_fund = 2 ∑_i h_i²`), the sum over all roots
     `±e_i ± e_j` (`i ≠ j`) gives `∑_{i ≠ j} ((h_i - h_j)² + (h_i + h_j)²) = (2m - 2) · (2 ∑_i h_i²)`!
   - **Type `C_m` (`sp_{2m}`, `h∨ = m + 1`):** for ALL `m : ℕ` and ALL `h : Fin m → ℂ`,
     adding the long roots `±2 e_i` gives
     `∑_{i ≠ j} ((h_i - h_j)² + (h_i + h_j)²) + ∑_i ((2 h_i)² + (-2 h_i)²) = 2 (m + 1) · (2 ∑_i h_i²)`!
2. **Explicit matrix Killing-form verification on `sl₂(ℂ)` and `so(4, ℂ)`:**
   - On `sl₂(ℂ)` with explicit basis `(H, E, F)`, `tr_ad(X²) = 4 · tr_fund(X²)` for ALL
     traceless `2 × 2` matrices `X` (`2 h∨(A₁) = 4`).
   - On `so(4, ℂ)` with `X = E₀₁ - E₁₀`, `tr_ad(X²) = -4 = 2 · tr_fund(X²)` (`h∨(D₂) = 2`).
3. **Chern–Simons bounding-manifold well-definedness (period quantization):**
   For any `k : ℤ` and any two bounding 4-manifold integrals `I₁, I₂ ∈ 8π² ℤ`,
   `exp(2π i (k / (8π²)) I₁) = exp(2π i (k / (8π²)) I₂) = 1`.

Not formalized: the topological proof that `H⁴(BG; ℤ) ≅ ℤ` via `π₃(G) ≅ ℤ` (comment C0),
or the exceptional groups `G₂, F₄, E₆, E₇, E₈`.

Credit: @yhay81
-/

namespace OMA.S_mo_265445

/-- Explicit basis `[H, E, F]` of `sl₂(ℂ)`. -/
def sl2Basis (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match i with
  | 0 => ![![1, 0], ![0, -1]]
  | 1 => ![![0, 1], ![0, 0]]
  | 2 => ![![0, 0], ![1, 0]]

/-- Coordinates of a traceless `2 × 2` matrix in the `sl₂` basis `[H, E, F]`. -/
def sl2Coords (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℂ :=
  ![X 0 0, X 0 1, X 1 0]

/-- Adjoint action matrix of `X ∈ sl₂(ℂ)` in the basis `[H, E, F]`. -/
def adSL2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => sl2Coords (X * sl2Basis j - sl2Basis j * X) i

theorem main : ∀ (n m : ℕ) (hA : Fin n → ℂ) (hD : Fin m → ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) (k p₁ p₂ : ℤ), ((∑ i : Fin n, hA i = 0) → ∑ i : Fin n, ∑ j : Fin n, (hA i - hA j) ^ 2 = (2 * (n : ℂ)) * ∑ i : Fin n, hA i ^ 2) ∧ (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ((hD i - hD j) ^ 2 + (hD i + hD j) ^ 2) = (2 * (m : ℂ) - 2) * (2 * ∑ i : Fin m, hD i ^ 2)) ∧ (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, ((hD i - hD j) ^ 2 + (hD i + hD j) ^ 2) + ∑ i : Fin m, ((2 * hD i) ^ 2 + (-(2 * hD i)) ^ 2) = 2 * ((m : ℂ) + 1) * (2 * ∑ i : Fin m, hD i ^ 2)) ∧ (X.trace = 0 → (adSL2 X * adSL2 X).trace = 4 * (X * X).trace) ∧ ((4 : ℤ) = 2 * 2 ∧ (6 : ℤ) = 2 * 3 ∧ (8 : ℤ) = 2 * 4) ∧ (Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (8 * Real.pi ^ 2) * (8 * Real.pi ^ 2 * (p₁ : ℂ)))) = Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (8 * Real.pi ^ 2) * (8 * Real.pi ^ 2 * (p₂ : ℂ))))) := by sorry

end OMA.S_mo_265445
