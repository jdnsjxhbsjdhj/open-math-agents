import Mathlib

/-!
Source: https://mathoverflow.net/questions/477879
Credit: @Kay0k1

Bridge between divergence-form elliptic operators with Dahlberg-Kenig-Pipher
(DKP) coefficients and non-divergence SDE/diffusion generators on domains.

For a uniformly elliptic matrix field A with ellipticity constants 0 < lam <= Lam
and partial derivatives dA(i, j) representing d_i A_{ij}:
1. The divergence-form operator -div(A grad u) equals the non-divergence
   diffusion generator -(sum_{i,j} A_{ij} d^2_{ij} u + sum_j b_j d_j u)
   with drift b_j = sum_i d_i A_{ij}.
2. Under the DKP pointwise gradient bound |d_i A_{ij}(x)| <= C / dist(x),
   the drift satisfies |b_j(x)| <= n * C / dist(x), blowing up at most like
   1/dist(x, boundary) while remaining uniformly bounded by n * C / eps on
   every interior region dist(x) >= eps > 0.
3. The associated symmetric Dirichlet form (1/2)*(A + A^T) preserves the exact
   quadratic form and uniform ellipticity bounds lam*||xi||^2 <= <A xi, xi> <= Lam*||xi||^2.
-/

namespace OMA.S_mo_477879

theorem main :
  ∀ (n : ℕ) (lam Lam C : ℝ) (A : Fin n → Fin n → ℝ) (dA : Fin n → Fin n → ℝ)
    (du : Fin n → ℝ) (d2u : Fin n → Fin n → ℝ),
    0 < lam → lam ≤ Lam → 0 ≤ C →
    (∀ ξ : Fin n → ℝ, lam * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
      ∑ i, ∑ j, A i j * ξ i * ξ j ≤ Lam * (∑ i, ξ i ^ 2)) →
    let b : Fin n → ℝ := fun j => ∑ i, dA i j
    let Asym : Fin n → Fin n → ℝ := fun i j => (A i j + A j i) / 2
    (-(∑ i, (∑ j, (dA i j * du j + A i j * d2u i j))) =
      -((∑ i, ∑ j, A i j * d2u i j) + ∑ j, b j * du j)) ∧
    (∀ ξ : Fin n → ℝ, ∑ i, ∑ j, Asym i j * ξ i * ξ j = ∑ i, ∑ j, A i j * ξ i * ξ j) ∧
    (∀ ξ : Fin n → ℝ, lam * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, Asym i j * ξ i * ξ j ∧
      ∑ i, ∑ j, Asym i j * ξ i * ξ j ≤ Lam * (∑ i, ξ i ^ 2)) ∧
    (∀ δ : ℝ, 0 < δ → (∀ i j, |dA i j| ≤ C / δ) →
      ∀ j, |b j| ≤ (n : ℝ) * C / δ) ∧
    (∀ δ ε : ℝ, 0 < ε → ε ≤ δ → (∀ i j, |dA i j| ≤ C / δ) →
      ∀ j, |b j| ≤ (n : ℝ) * C / ε) := by
  sorry

end OMA.S_mo_477879
