import OMAStatements.S_mo_184977
import Mathlib

open Matrix OMA.S_mo_184977 in
theorem OMA.solution : type_of% @OMA.S_mo_184977.main := by
  intro V _ _ G _ w hG
  let C := hG.coloringTwo
  let c : V → Bool := fun v => decide (C v = 0)
  have hc : ∀ {u v}, G.Adj u v → c u ≠ c v := by
    intro u v h
    have h1 : C u ≠ C v := C.valid h
    simp only [c, ne_eq, decide_eq_decide]
    omega
  have hS : signs c * signs c = 1 := by
    unfold signs
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext v
    by_cases h : c v <;> simp [h]
  have hconj : signs c * (-(plumb G w)) * signs c = plumb G (-w) := by
    ext i j
    unfold signs plumb
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij
      by_cases h : c i <;> simp [h]
    · by_cases ha : G.Adj i j
      · have := hc ha
        cases h1 : c i <;> cases h2 : c j <;> simp_all
      · simp [hij, ha]
  have hstar : star (signs c) = signs c := by
    unfold signs
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
  have hU : IsUnit (signs c) := IsUnit.of_mul_eq_one _ hS
  refine ⟨c, hS, hconj, ?_, ?_, ?_⟩
  · have := Matrix.IsUnit.posDef_star_left_conjugate_iff (x := -(plumb G w)) hU
    rw [hstar, hconj] at this
    exact this.symm
  · have := Matrix.IsUnit.posSemidef_star_left_conjugate_iff (x := -(plumb G w)) hU
    rw [hstar, hconj] at this
    exact this.symm
  · have hd : (signs c).det * (signs c).det = 1 := by
      rw [← Matrix.det_mul, hS, Matrix.det_one]
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hd, one_mul, Matrix.det_neg,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
