import Mathlib

/-!
# Vanishing of the Adjoint Gamma-Factor in Proposition `prop:HIIII`

Source: https://arxiv.org/abs/1811.05050 (`main.tex`, Section 5, Conjecture
`HII`, Conjecture `noincorr`, and Proposition `HIIII`).

Proposition `HIIII` proves that the Hiraga-Ichino-Ikeda formal degree
conjecture implies the non-existence of pure incorrigible supercuspidal
representations: if `φ` is pure and unramified, `Ad ∘ φ` is pure of weight `0`
and admits a nonzero fixed vector in `Lie(Ĝ)`, so `L(1 - s, Ad ∘ φ̂)` has no
pole at `s = 0` while `L(s, Ad ∘ φ)` has a pole at `s = 0`, forcing
`|γ(0, Ad ∘ φ, ψ)| = 0`, contradicting positivity of the formal degree `d(π)`.

We formalize the exact finite-dimensional Euler-factor and purity core of this
argument:
1. Purity of weight `0` for the adjoint action: if all eigenvalues `λ : Fin n → ℂ`
   have a common positive modulus `r > 0` (`∀ i, ‖λ i‖ = r`), then every ratio
   `λ i / λ j` (the eigenvalues of conjugation `Ad(Frob)`) satisfies
   `‖λ i / λ j‖ = 1` (and for `Ad` of a matrix with `n ≥ 1`, the identity matrix
   is a nonzero fixed vector of conjugation `X ↦ A * X * A⁻¹`).
2. Nonvanishing of `det(I - q⁻¹ T)` (no pole of `L(1 - s, V)` at `s = 0`):
   for every real `q > 1` and every complex matrix `T : Matrix (Fin d) (Fin d) ℂ`
   with `‖T.mulVec v‖ = ‖v‖` (or any diagonal/triangularizable `T` whose
   eigenvalues `μ : Fin d → ℂ` satisfy `‖μ i‖ = 1`), the inverse Euler factor
   `∏ i, (1 - (q : ℂ)⁻¹ * μ i)` is nonzero; more generally, for any matrix `T`
   with `‖T.mulVec v‖ = ‖v‖` for all `v` (unitary model), `1 - (q : ℂ)⁻¹ • T`
   has trivial kernel (hence nonzero determinant!).
3. Vanishing of `det(I - T)` (pole of `L(s, V)` at `s = 0`): for any matrix
   `T : Matrix (Fin d) (Fin d) ℂ` with a nonzero fixed vector `v ≠ 0`
   (`T.mulVec v = v`), `(1 - T).det = 0`.
4. Vanishing of the formal-degree gamma factor: whenever `ε : ℂ`, `L1 : ℂ`, and
   `Linv0 = 0`, the product `‖ε * L1 * Linv0‖ = 0`, so for every nonzero
   constant `c : ℝ` and every positive formal degree `d > 0`, `d ≠ c * ‖ε * L1 * Linv0‖`.

Not stated: Genestier-Lafforgue local Langlands parameters, global function
fields, Chebotarev density, local base change, and analytic continuation of
automorphic `L`-functions, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1811_05050

theorem main : (∀ (n : ℕ) (lam : Fin n → ℂ) (r : ℝ), 0 < r → (∀ i, ‖lam i‖ = r) → ∀ i j : Fin n, ‖lam i / lam j‖ = 1) ∧ (∀ (n : ℕ) (A : (Matrix (Fin n) (Fin n) ℂ)ˣ), 1 ≤ n → (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0 ∧ (A : Matrix (Fin n) (Fin n) ℂ) * 1 * ((A⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1) ∧ (∀ (d : ℕ) (q : ℝ) (μ : Fin d → ℂ), 1 < q → (∀ i, ‖μ i‖ = 1) → (∏ i : Fin d, (1 - (q : ℂ)⁻¹ * μ i)) ≠ 0) ∧ (∀ (d : ℕ) (q : ℝ) (T : Matrix (Fin d) (Fin d) ℂ), 1 < q → (∀ v : Fin d → ℂ, ‖T.mulVec v‖ = ‖v‖) → (1 - (q : ℂ)⁻¹ • T).det ≠ 0) ∧ (∀ (d : ℕ) (T : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ), v ≠ 0 → T.mulVec v = v → (1 - T).det = 0) ∧ (∀ (ε L1 : ℂ) (c d : ℝ), 0 < d → d ≠ c * ‖ε * L1 * (0 : ℂ)‖) := by sorry

end OMA.S_arxiv_1811_05050
