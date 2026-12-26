import OMAStatements.S_mo_146099
import Mathlib

namespace OMA_Helpers

theorem fricke4 {R : Type*} [CommRing R] (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 p q r a b c d x y z : R)
    (hp : a1 * a4 - a2 * a3 = p) (hq : b1 * b4 - b2 * b3 = q) (hr : c1 * c4 - c2 * c3 = r)
    (ha : a = a1 + a4) (hb : b = b1 + b4) (hc : c = c1 + c4)
    (hx : x = a1 * b1 + a2 * b3 + (a3 * b2 + a4 * b4))
    (hy : y = b1 * c1 + b2 * c3 + (b3 * c2 + b4 * c4))
    (hz : z = c1 * a1 + c2 * a3 + (c3 * a2 + c4 * a4))
    (hd : d = (a1 * b1 + a2 * b3) * c1 + (a1 * b2 + a2 * b4) * c3 +
      ((a3 * b1 + a4 * b3) * c2 + (a3 * b2 + a4 * b4) * c4)) :
    x ^ 2 * r + y ^ 2 * p + z ^ 2 * q + x * y * z -
        (a * b * r + c * d) * x - (b * c * p + a * d) * y - (c * a * q + b * d) * z +
        a ^ 2 * q * r + b ^ 2 * p * r + c ^ 2 * p * q + d ^ 2 + a * b * c * d - 4 * p * q * r = 0 := by
  subst hp hq hr ha hb hc hx hy hz hd
  ring

theorem trace_inv {R : Type*} [CommRing R] (M : Matrix.SpecialLinearGroup (Fin 2) R) :
    OMA.S_mo_146099.slTrace M⁻¹ = OMA.S_mo_146099.slTrace M := by
  simp [OMA.S_mo_146099.slTrace, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, add_comm]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_146099.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ A B
    simp only [OMA.S_mo_146099.slTrace, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · intro R _ A B
    have hA := A.det_coe
    have hB := B.det_coe
    rw [Matrix.det_fin_two] at hA hB
    simp only [OMA.S_mo_146099.slTrace, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    generalize A.1 0 0 = a1 at *
    generalize A.1 0 1 = a2 at *
    generalize A.1 1 0 = a3 at *
    generalize A.1 1 1 = a4 at *
    generalize B.1 0 0 = b1 at *
    generalize B.1 0 1 = b2 at *
    generalize B.1 1 0 = b3 at *
    generalize B.1 1 1 = b4 at *
    linear_combination ((b1 + b4) ^ 2 - 2 * (b1 * b4 - b2 * b3)) * hA + ((a1 + a4) ^ 2 - 2) * hB
  · intro R _ A B C D h
    have hD : OMA.S_mo_146099.slTrace D = OMA.S_mo_146099.slTrace (A * B * C) := by
      rw [← OMA_Helpers.trace_inv D, eq_inv_of_mul_eq_one_left h]
    have hA := A.det_coe
    have hB := B.det_coe
    have hC := C.det_coe
    rw [Matrix.det_fin_two] at hA hB hC
    intro a b c d x y z
    have key := OMA_Helpers.fricke4 _ _ _ _ _ _ _ _ _ _ _ _ 1 1 1 a b c d x y z hA hB hC
      (by simp [a, OMA.S_mo_146099.slTrace, Matrix.trace_fin_two])
      (by simp [b, OMA.S_mo_146099.slTrace, Matrix.trace_fin_two])
      (by simp [c, OMA.S_mo_146099.slTrace, Matrix.trace_fin_two])
      (by simp [x, OMA.S_mo_146099.slTrace, Matrix.trace_fin_two, Matrix.mul_apply])
      (by simp [y, OMA.S_mo_146099.slTrace, Matrix.trace_fin_two, Matrix.mul_apply])
      (by simp [z, OMA.S_mo_146099.slTrace, Matrix.trace_fin_two, Matrix.mul_apply])
      (by simp [d, hD, OMA.S_mo_146099.slTrace, Matrix.trace_fin_two, Matrix.mul_apply])
    linear_combination key
