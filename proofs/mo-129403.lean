import OMAStatements.S_mo_129403
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129403.main := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro F _ g X htr
    have hdet : IsUnit g.1.det := by rw [g.2]; exact isUnit_one
    have hmul : g.1⁻¹ * g.1 = 1 := Matrix.nonsing_inv_mul g.1 hdet
    have hmul' : g.1 * g.1⁻¹ = 1 := Matrix.mul_nonsing_inv g.1 hdet
    constructor
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hmul, Matrix.one_mul, htr]
    · rw [Matrix.det_mul, Matrix.det_mul, mul_comm g.1.det, mul_assoc, ← Matrix.det_mul,
        hmul', Matrix.det_one, mul_one]
  · intro a b c
    rw [Matrix.det_fin_two]
    simp
    ring
  · intro F _ h2 g
    have hdet : IsUnit g.1.det := by rw [g.2]; exact isUnit_one
    have hmul' : g.1 * g.1⁻¹ = 1 := Matrix.mul_nonsing_inv g.1 hdet
    constructor
    · intro h
      have hcomm : ∀ X : Matrix (Fin 2) (Fin 2) F, X.trace = 0 → g.1 * X = X * g.1 := by
        intro X hX
        calc g.1 * X = (g.1 * X * g.1⁻¹) * g.1 := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul g.1 hdet, Matrix.mul_one]
          _ = X * g.1 := by rw [h X hX]
      have hH := hcomm !![1, 0; 0, -1] (by simp [Matrix.trace, Fin.sum_univ_two])
      have hE := hcomm !![0, 1; 0, 0] (by simp [Matrix.trace, Fin.sum_univ_two])
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 1) hH
      have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 1 0) hH
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 0) hE
      have h01' := congrArg (fun M : Matrix (Fin 2) (Fin 2) F ↦ M 0 1) hE
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 h00 h01'
      have hg01 : g.1 0 1 = 0 :=
        (mul_eq_zero.mp (show (2 : F) * g.1 0 1 = 0 by linear_combination -h01)).resolve_left h2
      have hg10 : g.1 1 0 = 0 :=
        (mul_eq_zero.mp (show (2 : F) * g.1 1 0 = 0 by linear_combination h10)).resolve_left h2
      have hdiag : g.1 0 0 = g.1 1 1 := h01'
      have hsq : g.1 0 0 ^ 2 = 1 := by
        have hd := g.2
        rw [Matrix.det_fin_two, hg01, hg10, ← hdiag] at hd
        linear_combination hd
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · left; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hg01, hg10, ← hdiag, h1]
      · right; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [hg01, hg10, ← hdiag, h1]
    · rintro (rfl | rfl) X _
      · simp
      · have hinv : (-(1 : Matrix (Fin 2) (Fin 2) F))⁻¹ = -1 :=
          Matrix.inv_eq_right_inv (by simp)
        change -(1 : Matrix (Fin 2) (Fin 2) F) * X * (-(1 : Matrix (Fin 2) (Fin 2) F))⁻¹ = X
        rw [hinv]; simp
