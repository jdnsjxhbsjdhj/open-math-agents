import OMAStatements.S_mo_403077
import Mathlib

open OMA.S_mo_403077 in
theorem OMA.solution : type_of% @OMA.S_mo_403077.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ φ g
    have h1 : Matrix.trace (g.val * φ * g.inv) = Matrix.trace φ := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]
    have h2 : (g.val * φ * g.inv).det = φ.det := by
      rw [Matrix.det_mul_comm, ← Matrix.mul_assoc, g.inv_val, Matrix.one_mul]
    refine ⟨h1, h2, ?_, ?_⟩
    · unfold hitchinDisc
      rw [h1, h2]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
  · intro k _ h2 a b
    constructor
    · rintro ⟨y, h, h'⟩
      linear_combination (-4) * h + (2 * y - a) * h'
    · intro h
      refine ⟨a / 2, ?_, ?_⟩
      · field_simp
        linear_combination (-1) * h
      · field_simp
        ring
  · intro k _ φ
    have ch : φ * φ - Matrix.trace φ • φ + φ.det • (1 : Matrix (Fin 2) (Fin 2) k) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
    constructor
    · rintro ⟨h, h'⟩
      simpa [h, h'] using ch
    · intro h
      have hd : φ.det = 0 := by
        have := congrArg Matrix.det h
        rw [Matrix.det_mul, Matrix.det_zero] at this
        exact mul_self_eq_zero.mp this
      refine ⟨?_, hd⟩
      rw [h, hd] at ch
      have h3 : Matrix.trace φ • φ = 0 := by simpa using ch
      rcases smul_eq_zero.mp h3 with h4 | h4
      · exact h4
      · rw [h4, Matrix.trace_zero]
  · intro k _
    have hne : nilpE k ≠ 0 := by
      intro h
      have := congrFun (congrFun h 0) 1
      simp [nilpE] at this
    refine ⟨hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [nilpE, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [nilpE, Matrix.trace_fin_two]
    · simp [nilpE, Matrix.det_fin_two]
    · simp [hitchinDisc, nilpE, Matrix.trace_fin_two, Matrix.det_fin_two]
    · intro t
      constructor <;> simp [nilpE, Matrix.trace_fin_two, Matrix.det_fin_two]
    · rintro ⟨g, hg⟩
      apply hne
      rw [← hg, Matrix.mul_zero, Matrix.zero_mul]
