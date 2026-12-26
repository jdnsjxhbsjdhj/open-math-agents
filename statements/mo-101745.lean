import Mathlib

/-!
# Cl_n-Linear Relative Index Identities and Block-Stabilized Fredholm Cancellation

Source: https://mathoverflow.net/q/101745 (question body).

The question asks whether Gromov and Lawson's relative index theorem
`ind_a(D_1^+, D_0^+) = ind_t(D_1^+, D_0^+)` holds for `Cl_n`-linear Dirac
operators (taking values in `KO_*`), when `D_0` and `D_1` coincide outside a
compact set.

We formalize the three concrete algebraic components:
1. Relative index cocycle / additivity laws: for any finite-dimensional model
   `relInd A B = finrank ker A - finrank ker B` (in `ℤ`), we have
   `relInd A A = 0`, antisymmetry `relInd A B = -relInd B A`, and cocycle
   additivity `relInd A C = relInd A B + relInd B C`.
2. Excision / exterior cancellation (algebraic model of coinciding outside a
   compact set): for block-diagonal operators `Matrix.fromBlocks A₀ 0 0 C` and
   `Matrix.fromBlocks B₀ 0 0 C` over a field `K`, the common exterior block `C`
   cancels completely:
   `finrank ker (diag(A₀, C)) - finrank ker (diag(B₀, C)) = finrank ker A₀ - finrank ker B₀`.
3. Real Clifford generator relations for `Cl_n` (using `CliffordAlgebra` on
   `Fin n → ℝ` with negative-definite quadratic form `Q(x) = -∑ x_i^2`):
   `(ι e_i)^2 = -1` and `ι e_i * ι e_j + ι e_j * ι e_i = 0` for `i ≠ j`.

Not stated: complete Riemannian manifolds, Dirac operators strictly positive at
infinity, Gromov-Lawson relative index theorem, and real `KO_*`-homology.

Credit: @yhay81
-/

namespace OMA.S_mo_101745

universe u

/-- Relative kernel-dimension index `dim ker A - dim ker B` in `ℤ`. -/
noncomputable def relInd {K : Type u} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) : ℤ :=
  (Module.finrank K (LinearMap.ker A.mulVecLin) : ℤ) -
  (Module.finrank K (LinearMap.ker B.mulVecLin) : ℤ)

/-- Negative-definite symmetric bilinear form `B(x, y) = -∑ x_i y_i` on `ℝ^n`. -/
def negBil (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => -∑ i : Fin n, x i * y i)
    (fun x₁ x₂ y => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
    (fun x y₁ y₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; ring)

/-- Negative-definite quadratic form `Q(x) = -∑ x_i^2` generating real `Cl_n`. -/
def negQuad (n : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  LinearMap.BilinMap.toQuadraticMap (negBil n)

theorem main : (∀ (K : Type u) [Field K] (n : ℕ) (A B C : Matrix (Fin n) (Fin n) K), relInd A A = 0 ∧ relInd A B = -relInd B A ∧ relInd A C = relInd A B + relInd B C) ∧ (∀ (K : Type u) [Field K] (m n : ℕ) (A₀ B₀ : Matrix (Fin m) (Fin m) K) (C : Matrix (Fin n) (Fin n) K), (Module.finrank K (LinearMap.ker (Matrix.fromBlocks A₀ 0 0 C).mulVecLin) : ℤ) - (Module.finrank K (LinearMap.ker (Matrix.fromBlocks B₀ 0 0 C).mulVecLin) : ℤ) = (Module.finrank K (LinearMap.ker A₀.mulVecLin) : ℤ) - (Module.finrank K (LinearMap.ker B₀.mulVecLin) : ℤ)) ∧ (∀ (n : ℕ) (i j : Fin n), CliffordAlgebra.ι (negQuad n) (Pi.single i 1) * CliffordAlgebra.ι (negQuad n) (Pi.single i 1) = -1 ∧ (i ≠ j → CliffordAlgebra.ι (negQuad n) (Pi.single i 1) * CliffordAlgebra.ι (negQuad n) (Pi.single j 1) + CliffordAlgebra.ι (negQuad n) (Pi.single j 1) * CliffordAlgebra.ι (negQuad n) (Pi.single i 1) = 0)) := by sorry

end OMA.S_mo_101745
