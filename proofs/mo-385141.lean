import OMAStatements.S_mo_385141
import Mathlib

open OMA.S_mo_385141 in
theorem OMA.solution : type_of% @OMA.S_mo_385141.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m U V hU hV
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      simp [hU, hV]
    · exact Matrix.det_fromBlocks_zero₂₁ U 0 V
    · have h := Matrix.conjTranspose_kronecker U V
      have h2 := Matrix.mul_kronecker_mul U.conjTranspose U V.conjTranspose V
      rw [hU, hV, Matrix.one_kronecker_one] at h2
      exact (congrArg (· * Matrix.kroneckerMap (· * ·) U V) h).trans h2.symm
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (simp [pauli1, pauli2, pauli3, Matrix.det_fin_two]; done)
      | (ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two])
  · intro a1 a2 b1 b2
    ring
  · intro x1 y1 x2 y2
    refine ⟨?_, ?_, ?_⟩
    · ext <;> simp <;> ring
    · simp
    · simp
