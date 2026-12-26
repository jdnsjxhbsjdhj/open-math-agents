import OMAStatements.S_mo_186634
import Mathlib

open OMA.S_mo_186634

theorem OMA.solution : type_of% @OMA.S_mo_186634.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by rw [Matrix.det_fin_two]; simp [dtT],
      by rw [Matrix.det_fin_two]; simp [dtU],
      by rw [Matrix.det_fin_two]; simp [matS], ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
    · have hs2 : matS * matS = -1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two, hs2]; simp
    · ext i j; fin_cases i <;> fin_cases j <;> simp [matS, dtT, dtU, Matrix.mul_apply, Fin.sum_univ_two]
  · intro n
    have hpow : dtT ^ n = matIn n := by
      induction n with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [matIn]
      | succ n ih =>
        rw [pow_succ, ih]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [matIn, dtT, Matrix.mul_apply, Fin.sum_univ_two]
        ring
    refine ⟨hpow, ?_, ?_, ?_, ?_⟩
    · rw [hpow, Matrix.det_fin_two]; simp [matIn]
    · rw [hpow, Matrix.trace_fin_two]; simp [matIn]
    · rw [hpow, Matrix.det_neg, Fintype.card_fin, Matrix.det_fin_two]; simp [matIn]
    · rw [hpow, Matrix.trace_neg, Matrix.trace_fin_two]; simp [matIn]
  · dsimp only
    have hM2 : dtT * dtU = Matrix.of fun (i j : Fin 2) => match i, j with
        | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [dtT, dtU, Matrix.mul_apply, Fin.sum_univ_two]
    have hM3 : dtT * dtU * dtT = Matrix.of fun (i j : Fin 2) => match i, j with
        | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0 := by
      rw [hM2]; ext i j; fin_cases i <;> fin_cases j <;> simp [dtT, Matrix.mul_apply, Fin.sum_univ_two]
    have hM2_2 : (dtT * dtU) ^ 2 = Matrix.of fun (i j : Fin 2) => match i, j with
        | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => 0 := by
      rw [pow_two, hM2]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hM2_3 : (dtT * dtU) ^ 3 = -1 := by
      rw [pow_succ, hM2_2, hM2]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hM2_4 : (dtT * dtU) ^ 4 = Matrix.of fun (i j : Fin 2) => match i, j with
        | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => -1 := by
      rw [pow_succ, hM2_3, hM2]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hM2_5 : (dtT * dtU) ^ 5 = Matrix.of fun (i j : Fin 2) => match i, j with
        | 0, 0 => 1 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := by
      rw [pow_succ, hM2_4, hM2]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hM2_6 : (dtT * dtU) ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, hM2_3]; simp
    have hM3_2 : (dtT * dtU * dtT) ^ 2 = -1 := by
      rw [pow_two, hM3]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hM3_3 : (dtT * dtU * dtT) ^ 3 = Matrix.of fun (i j : Fin 2) => match i, j with
        | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0 := by
      rw [pow_succ, hM3_2, hM3]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hM3_4 : (dtT * dtU * dtT) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hM3_2]; simp
    refine ⟨by rw [hM2, Matrix.det_fin_two]; simp,
      by rw [hM2, Matrix.trace_fin_two]; simp,
      hM2_3, hM2_6,
      by rw [hM3, Matrix.det_fin_two]; simp,
      by rw [hM3, Matrix.trace_fin_two]; simp,
      hM3_2, hM3_4,
      by rw [hM2_2, Matrix.trace_fin_two]; simp,
      by rw [← pow_mul]; exact hM2_6,
      hM2_3,
      by rw [hM2_4, Matrix.trace_fin_two]; simp,
      by rw [← pow_mul, show 4 * 3 = 6 * 2 by rfl, pow_mul, hM2_6, one_pow],
      by rw [hM3_3, Matrix.trace_fin_two]; simp,
      by rw [← pow_mul, show 3 * 4 = 4 * 3 by rfl, pow_mul, hM3_4, one_pow],
      by rw [hM2_5, Matrix.trace_fin_two]; simp,
      by rw [← pow_mul, show 5 * 6 = 6 * 5 by rfl, pow_mul, hM2_6, one_pow],
      by rw [← pow_succ']; exact hM2_6,
      by rw [← pow_succ']; exact hM3_4,
      by rw [← pow_add]; exact hM2_6⟩
