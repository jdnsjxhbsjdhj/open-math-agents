import OMAStatements.S_mo_92098
import Mathlib

open OMA.S_mo_92098
-- Rank-one determinant: a = 0 by cases on n (det of vecMulVec is 0 for n at least 2), a nonzero by the matrix determinant lemma.
-- Hessian entries computed from HasFDerivAt chains and one simp.

lemma L {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (a b : ℝ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.vecMulVec x x).det =
      a ^ (n - 1) * (b * ∑ i, x i ^ 2 + a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases n with _ | _ | n <;> simp_all [Matrix.det_unique, sq, Matrix.vecMulVec_apply, Matrix.det_vecMulVec]
  rw [show a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.vecMulVec x x =
        a • (1 + Matrix.replicateCol Unit ((b / a) • x) * Matrix.replicateRow Unit x) by
      rw [← Matrix.vecMulVec_eq]; ext i j; simp [Matrix.one_apply, Matrix.vecMulVec_apply, mul_add]; field_simp,
    Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin, ← pow_sub_one_mul (by omega : n ≠ 0)]
  simp [dotProduct_smul, show x ⬝ᵥ x = ∑ i, x i ^ 2 by simp [dotProduct, sq]]
  field_simp; ring

theorem OMA.solution : type_of% @OMA.S_mo_92098.main := by
  intro n hn f hf hf' x
  have hQ (y : Fin n → ℝ) := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) i y).pow 2
  have D (j : Fin n) : (fun y => fderiv ℝ (fun y => f (∑ i, y i ^ 2)) y (Pi.single j 1)) =
      fun y => deriv f (∑ i, y i ^ 2) * (2 * y j) := funext fun y => by
    have h : HasFDerivAt (fun y => f (∑ i, y i ^ 2)) _ y := (hf _).hasDerivAt.comp_hasFDerivAt y (hQ y)
    simp [h.fderiv, Pi.single_apply]
  rw [← L hn]
  congr
  ext i j
  have h : HasFDerivAt (fun y => deriv f (∑ i, y i ^ 2) * (2 * y j)) _ x := ((hf' _).hasDerivAt.comp_hasFDerivAt x (hQ x)).mul ((hasFDerivAt_apply j x).const_mul (2 : ℝ))
  simp [hessian, D, h.fderiv, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.single_apply, eq_comm]
  split_ifs <;> ring
