import Mathlib

/-!
# Spectral Flow of Dirac vs. Curl-Div Operator for SU(2) and U(2) Bundles

Source: https://mathoverflow.net/q/361588 (question body and comments C0, C1, C2).

For an `SU(2)` bundle `E` over a closed 3-manifold `M` and a loop of connections `A(t)` (`t ∈ [0,1]`),
the question compares the spectral flow of the twisted Dirac operator `D_A` with that of the
curl-div (odd signature) operator `L_A = [[0, d_A*], [d_A, * d_A]]` on `Ω^0(ad E) ⊕ Ω^1(ad E)`.
Comments C0-C2 identify the Atiyah-Singer index ratio on `M × S^1`: `SF(L_t) = -8 SF(D_t)` for
`SU(2)` bundles (correcting a hasty factor `2` that arose from thinking about general `U(2)` bundles).

We formalize:
1. The finite-dimensional block model `curlDiv d c = [[0, dᵀ], [d, c]]` with symmetric `c` (`cᵀ = c`)
   and flatness `c * d = 0`: it is symmetric, its square decouples as `[[dᵀ d, 0], [0, d dᵀ + c²]]`,
   its quadratic energy is `‖d f‖² + ‖dᵀ α‖² + ‖c α‖² ≥ 0`, and `ker (curlDiv d c) = ker d × (ker dᵀ ∩ ker c)`.
2. Explicit `su(2)` fundamental (`2 × 2` skew-Hermitian) and adjoint (`3 × 3` skew-symmetric)
   representations, proving `[T_i, T_j] = ε_{ijk} T_k` and the universal Killing/Dynkin-index
   ratio `tr(ad(X)²) = 4 · tr(X²)` for all `X ∈ su(2)` (with `tr(X²) = -(1/2) ‖v‖²`, `tr(ad(X)²) = -2 ‖v‖²`).
3. Chern character and Atiyah-Singer index degree-4 densities on `M × S^1` (where `p_1(M × S^1) = 0`)
   for any `U(2)` bundle with Chern roots `(x, y)` (`c_1 = x + y`, `c_2 = x y`):
   - `ch_0(E) = 2`, `ch_2(E) = c_1`, `ch_4(E) = (x² + y²) / 2 = (c_1² - 2 c_2) / 2`,
   - `ch(E) · ch(E*) - 1` has degree-0 part `3`, degree-2 part `0`, and degree-4 part `c_1² - 4 c_2`,
   - `ind_D = ch_4(E) = (c_1² - 2 c_2) / 2` and `ind_L = -2 · ch_4(ad_ℂ E) = -2 (c_1² - 4 c_2)`,
   - exact `SU(2)` spectral-flow ratio `ind_L = -8 · ind_D` holds **if and only if** `c_1 = 0`,
     in which case `ind_D = -c_2` and `ind_L = 8 c_2` (giving `8 c_2 = -8 (-c_2)` and ruling out `2 (-c_2)`
     whenever `c_2 ≠ 0`).

Not formalized: the analytic Atiyah-Patodi-Singer index theorem on infinite-dimensional Sobolev
spaces or gauge-group quotients on a 3-manifold `M`.

Credit: @yhay81
-/

namespace OMA.S_mo_361588

/-- Block curl-div operator `[[0, dᵀ], [d, c]]` on `(Fin n → ℝ) × (Fin m → ℝ)`. -/
def curlDiv {n m : ℕ} (d : Matrix (Fin m) (Fin n) ℝ) (c : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks 0 d.transpose d c

/-- `2 × 2` anti-Hermitian basis matrices `T_0, T_1, T_2` of `su(2)` with `[T_i, T_j] = ε_{ijk} T_k`. -/
noncomputable def su2Fund : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![0, -Complex.I / 2], ![-Complex.I / 2, 0]]
  | 1 => ![![0, -1 / 2], ![1 / 2, 0]]
  | 2 => ![![-Complex.I / 2, 0], ![0, Complex.I / 2]]

/-- Levi-Civita symbol `ε_{ijk}` over `ℝ`. -/
def eps3 (i j k : Fin 3) : ℝ :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
  else 0

/-- `3 × 3` adjoint representation matrix `(ad T_i)_{jk} = -ε_{ijk} = ε_{ikj}`. -/
def su2Adj (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j k => eps3 i k j

/-- Degree-`k` component of `ch(x) + ch(y)` via truncated Taylor polynomials in `ℚ`. -/
def ch2Fund (x y : ℚ) (deg : ℕ) : ℚ :=
  (x ^ deg + y ^ deg) / (Nat.factorial deg : ℚ)

/-- Degree-`k` component of `ch(E ⊗ E*) - ch(1) = e^{x-y} + e^{y-x} + 1` in `ℚ`. -/
def ch2Adj (x y : ℚ) (deg : ℕ) : ℚ :=
  ((x - y) ^ deg + (y - x) ^ deg + if deg = 0 then 1 else 0) / (Nat.factorial deg : ℚ)

theorem main : (∀ (n m : ℕ) (d : Matrix (Fin m) (Fin n) ℝ) (c : Matrix (Fin m) (Fin m) ℝ), c.transpose = c → c * d = 0 → (curlDiv d c).transpose = curlDiv d c ∧ curlDiv d c * curlDiv d c = Matrix.fromBlocks (d.transpose * d) 0 0 (d * d.transpose + c * c) ∧ (∀ (f : Fin n → ℝ) (α : Fin m → ℝ), let v := Sum.elim f α; dotProduct v ((curlDiv d c * curlDiv d c).mulVec v) = dotProduct (d.mulVec f) (d.mulVec f) + dotProduct (d.transpose.mulVec α) (d.transpose.mulVec α) + dotProduct (c.mulVec α) (c.mulVec α) ∧ 0 ≤ dotProduct v ((curlDiv d c * curlDiv d c).mulVec v) ∧ ((curlDiv d c).mulVec v = 0 ↔ d.mulVec f = 0 ∧ d.transpose.mulVec α = 0 ∧ c.mulVec α = 0))) ∧ (∀ i j : Fin 3, su2Fund i * su2Fund j - su2Fund j * su2Fund i = ∑ k : Fin 3, (eps3 i j k : ℂ) • su2Fund k) ∧ (∀ i j : Fin 3, su2Adj i * su2Adj j - su2Adj j * su2Adj i = ∑ k : Fin 3, eps3 i j k • su2Adj k) ∧ (∀ v : Fin 3 → ℝ, let X : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : Fin 3, (v i : ℂ) • su2Fund i; let A : Matrix (Fin 3) (Fin 3) ℝ := ∑ i : Fin 3, v i • su2Adj i; (X * X).trace = (-(1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) : ℂ) ∧ (A * A).trace = -2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ∧ ((A * A).trace : ℂ) = 4 * (X * X).trace) ∧ (∀ x y : ℚ, let c1 := x + y; let c2 := x * y; ch2Fund x y 0 = 2 ∧ ch2Fund x y 1 = c1 ∧ ch2Fund x y 2 = (c1 ^ 2 - 2 * c2) / 2 ∧ ch2Adj x y 0 = 3 ∧ ch2Adj x y 1 = 0 ∧ ch2Adj x y 2 = c1 ^ 2 - 4 * c2 ∧ (let indD := ch2Fund x y 2; let indL := -2 * ch2Adj x y 2; (indL = -8 * indD ↔ c1 = 0) ∧ (c1 = 0 → indD = -c2 ∧ indL = 8 * c2) ∧ (c1 = 0 → c2 ≠ 0 → indL ≠ 2 * indD))) := by sorry

end OMA.S_mo_361588
