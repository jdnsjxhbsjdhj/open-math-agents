import OMAStatements.S_mo_221491
import Mathlib

namespace OMA.P_mo_221491

open OMA.S_mo_221491

/-- Quaternion multiplication on `R⁴` with parameters `(a, b)` (`i² = a, j² = b, ij = -ji`). -/
def qMul {R : Type*} [CommRing R] (a b : R) (x y : (R × R) × (R × R)) : (R × R) × (R × R) :=
  ((x.1.1 * y.1.1 + a * x.1.2 * y.1.2 + b * x.2.1 * y.2.1 - a * b * x.2.2 * y.2.2,
    x.1.1 * y.1.2 + x.1.2 * y.1.1 - b * x.2.1 * y.2.2 + b * x.2.2 * y.2.1),
   (x.1.1 * y.2.1 + x.2.1 * y.1.1 + a * x.1.2 * y.2.2 - a * x.2.2 * y.1.2,
    x.1.1 * y.2.2 + x.2.2 * y.1.1 + x.1.2 * y.2.1 - x.2.1 * y.1.2))

/-- Quaternion conjugation. -/
def qConj {R : Type*} [CommRing R] (x : (R × R) × (R × R)) : (R × R) × (R × R) :=
  ((x.1.1, -x.1.2), (-x.2.1, -x.2.2))

/-- Cayley–Dickson octonion multiplication on `H × H` with parameter `c`. -/
def oMul {R : Type*} [CommRing R] (a b c : R)
    (x y : ((R × R) × (R × R)) × ((R × R) × (R × R))) :
    ((R × R) × (R × R)) × ((R × R) × (R × R)) :=
  (qMul a b x.1 y.1 |> fun u =>
     let v := qMul a b (qConj y.2) x.2
     ((u.1.1 + c * v.1.1, u.1.2 + c * v.1.2), (u.2.1 + c * v.2.1, u.2.2 + c * v.2.2)),
   qMul a b y.2 x.1 |> fun u =>
     let v := qMul a b x.2 (qConj y.1)
     ((u.1.1 + v.1.1, u.1.2 + v.1.2), (u.2.1 + v.2.1, u.2.2 + v.2.2)))

end OMA.P_mo_221491

set_option maxHeartbeats 800000 in
open OMA.P_mo_221491 OMA.S_mo_221491 in
theorem OMA.solution : type_of% @OMA.S_mo_221491.main := by
  intro R _ a b c x₁ y₁ x₂ y₂ x₃ y₃ A x y z
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(x₁.1 * y₁.1 + a * x₁.2 * y₁.2, x₁.1 * y₁.2 + x₁.2 * y₁.1), ?_⟩
    unfold pf1; ring
  · refine ⟨qMul a b x₂ y₂, ?_⟩
    unfold pf2 qMul; ring
  · refine ⟨oMul a b c x₃ y₃, ?_⟩
    dsimp only [pf3, pf2, oMul, qMul, qConj]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [freudAdj, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag,
        Matrix.det_fin_three, Fin.sum_univ_three, smul_eq_mul, Fin.isValue]
      simp [Fin.ext_iff]
      ring
  · intro D htr h0
    have hsum : x + y + z = 0 := by
      simpa [D, Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h0
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h0
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) h0
    simp [D, freudAdj, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag, Fin.sum_univ_three] at h00 h11 h22
    have hxy : y * z = 0 := by linear_combination h00
    have hxz : x * z = 0 := by linear_combination h11
    have hyz : x * y = 0 := by linear_combination h22
    have hsq : x ^ 2 + y ^ 2 + z ^ 2 = 0 := by nlinarith only [hsum, hxy, hxz, hyz]
    exact ⟨by nlinarith only [hsq, sq_nonneg y, sq_nonneg z],
           by nlinarith only [hsq, sq_nonneg x, sq_nonneg z],
           by nlinarith only [hsq, sq_nonneg x, sq_nonneg y]⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    · simp [Matrix.det_diagonal, Fin.prod_univ_three]
    · intro h
      have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
      simp at this
