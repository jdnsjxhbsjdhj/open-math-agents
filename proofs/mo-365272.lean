import OMAStatements.S_mo_365272
import Mathlib

open OMA.S_mo_365272

theorem OMA.solution : type_of% @OMA.S_mo_365272.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) First variation of Chern-Simons polynomial = 2 * tr(B * (dA + A^2))
    intro n A dA B dB hibp
    have hexpand : ∀ t : ℝ,
        csPoly n (A + t • B) (dA + t • dB) =
          csPoly n A dA +
          t * (2 * Matrix.trace (B * (dA + A * A))) +
          t ^ 2 * Matrix.trace (B * dB + (2 : ℝ) • (A * B * B)) +
          t ^ 3 * ((2 / 3 : ℝ) * Matrix.trace (B * B * B)) := fun t => by
      unfold csPoly
      have h1 : (A + t • B) * (dA + t • dB) =
          A * dA + t • (A * dB) + t • (B * dA) + (t ^ 2) • (B * dB) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_smul, ← sq]
        abel
      have h2 : (A + t • B) * (A + t • B) * (A + t • B) =
          A * A * A + t • (B * A * A + A * B * A + A * A * B) +
          (t ^ 2) • (A * B * B + B * A * B + B * B * A) +
          (t ^ 3) • (B * B * B) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, smul_smul]
        rw [show t * t = t ^ 2 by ring, show t * t ^ 2 = t ^ 3 by ring]
        abel
      have hcyc1 : Matrix.trace (A * B * A) = Matrix.trace (B * A * A) := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm A (B * A)]
      have hcyc2 : Matrix.trace (A * A * B) = Matrix.trace (B * A * A) := by
        rw [Matrix.trace_mul_comm (A * A) B, ← Matrix.mul_assoc]
      have hcyc3 : Matrix.trace (B * A * B) = Matrix.trace (A * B * B) := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm B (A * B)]
      have hcyc4 : Matrix.trace (B * B * A) = Matrix.trace (A * B * B) := by
        rw [Matrix.trace_mul_comm (B * B) A, ← Matrix.mul_assoc]
      rw [h1, h2]
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        hcyc1, hcyc2, hcyc3, hcyc4, hibp, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      ring
    rw [funext hexpand]
    have hd : HasDerivAt (fun t : ℝ =>
        csPoly n A dA +
        t * (2 * Matrix.trace (B * (dA + A * A))) +
        t ^ 2 * Matrix.trace (B * dB + (2 : ℝ) • (A * B * B)) +
        t ^ 3 * ((2 / 3 : ℝ) * Matrix.trace (B * B * B)))
        (2 * Matrix.trace (B * (dA + A * A))) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * Matrix.trace (B * (dA + A * A)))).const_add
        (csPoly n A dA)
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (Matrix.trace (B * dB + (2 : ℝ) • (A * B * B)))
      have h3 := (hasDerivAt_pow 3 (0 : ℝ)).mul_const ((2 / 3 : ℝ) * Matrix.trace (B * B * B))
      exact ((h1.fun_add h2).fun_add h3).congr_deriv (by ring)
    exact hd.deriv
  · -- (2) su(2) basis tracelessness and skew-Hermiticity
    refine ⟨by simp [Matrix.trace, Matrix.diag, su2T1],
      by simp [Matrix.trace, Matrix.diag, su2T2],
      by simp [Matrix.trace, Matrix.diag, su2T3], ?_, ?_, ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply]
      fin_cases i <;> fin_cases j <;> simp [su2T1]
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply]
      fin_cases i <;> fin_cases j <;> simp [su2T2]
    · ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply]
      fin_cases i <;> fin_cases j <;> simp [su2T3]
  · -- (3) su(2) commutation relations
    refine ⟨?_, ?_, ?_⟩
    · ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> (simp [su2T1, su2T2, su2T3]; try ring)
    · ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> (simp [su2T1, su2T2, su2T3]; try ring)
    · ext i j; rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> (simp [su2T1, su2T2, su2T3]; try ring)
  · -- (4) su(2) negative-definite trace/Killing form
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two];
       simp [su2T1, su2T2, su2T3]; try ring)
  · -- (5) Z-shift invariance of exp(2 * pi * i * CS)
    intro c k
    have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ((c + (k : ℝ) : ℝ) : ℂ) =
        2 * ↑Real.pi * Complex.I * (c : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
