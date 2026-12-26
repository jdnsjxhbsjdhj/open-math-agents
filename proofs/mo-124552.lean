import OMAStatements.S_mo_124552
import Mathlib

namespace OMA_Helpers
open Matrix

lemma trace_iso {m n k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ)
    (h : Vᵀ * V = 1) : trace ((M * Vᵀ)ᵀ * (M * Vᵀ)) = trace (Mᵀ * M) := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc, h, Matrix.mul_one]

lemma trace_nonneg' {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ trace (Mᵀ * M) := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma proj_le {m n : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (h1 : Pᵀ = P) (h2 : P * P = P) :
    trace (((1 - P) * B)ᵀ * ((1 - P) * B)) ≤ trace (Bᵀ * B) := by
  have h := trace_nonneg' (P * B)
  have e1 : (P * B)ᵀ * (P * B) = Bᵀ * (P * B) := by
    rw [transpose_mul, h1, Matrix.mul_assoc, ← Matrix.mul_assoc P P B, h2]
  have e2 : ((1 - P) * B)ᵀ * ((1 - P) * B) = Bᵀ * B - Bᵀ * (P * B) := by
    have h3 : (1 - P) * (1 - P) = 1 - P := by
      simp [Matrix.mul_sub, Matrix.sub_mul, h2]
    rw [transpose_mul, transpose_sub, transpose_one, h1, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 - P) (1 - P) B, h3, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
  rw [e1] at h
  rw [e2, trace_sub]
  linarith

lemma pyth {m n k r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (N : Matrix (Fin m) (Fin k) ℝ)
    (V1 : Matrix (Fin n) (Fin k) ℝ) (V2 : Matrix (Fin n) (Fin r) ℝ) (h : V2ᵀ * V1 = 0) :
    trace ((M * V2ᵀ - N * V1ᵀ)ᵀ * (M * V2ᵀ - N * V1ᵀ)) =
      trace ((M * V2ᵀ)ᵀ * (M * V2ᵀ)) + trace ((N * V1ᵀ)ᵀ * (N * V1ᵀ)) := by
  have c1 : trace ((N * V1ᵀ)ᵀ * (M * V2ᵀ)) = 0 := by
    rw [trace_mul_comm, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc V2ᵀ, h]
    simp
  have c2 : trace ((M * V2ᵀ)ᵀ * (N * V1ᵀ)) = 0 := by
    rw [← trace_transpose, transpose_mul, transpose_transpose, c1]
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, c1, c2]
  ring

end OMA_Helpers

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_124552.main := by
  intro m n k r l A V1 V2 Om W P h1 h2 h21 hs hW hPt hPP hPA F
  have key : A - A * Om * (W * V1ᵀ) =
      A * V2 * V2ᵀ - A * V2 * (V2ᵀ * Om) * W * V1ᵀ := by
    have a1 : A = A * V1 * V1ᵀ + A * V2 * V2ᵀ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hs, Matrix.mul_one]
    have a2 : A * Om * (W * V1ᵀ) =
        A * V1 * V1ᵀ + A * V2 * (V2ᵀ * Om) * W * V1ᵀ := by
      calc A * Om * (W * V1ᵀ) = (A * V1 * V1ᵀ + A * V2 * V2ᵀ) * Om * (W * V1ᵀ) := by rw [← a1]
        _ = A * V1 * (V1ᵀ * Om * W) * V1ᵀ + A * V2 * (V2ᵀ * Om) * W * V1ᵀ := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = _ := by rw [hW, Matrix.mul_one]
    rw [a2]
    nth_rewrite 1 [a1]
    abel
  have hz : P * (A * Om * (W * V1ᵀ)) = A * Om * (W * V1ᵀ) := by
    rw [← Matrix.mul_assoc, hPA]
  refine ⟨?_, OMA_Helpers.trace_iso _ _ h2, OMA_Helpers.trace_iso _ _ h1, ?_⟩
  · have e : (1 - P) * A = (1 - P) * (A * V2 * V2ᵀ - A * V2 * (V2ᵀ * Om) * W * V1ᵀ) := by
      rw [← key, Matrix.mul_sub, Matrix.sub_mul 1 P (A * Om * (W * V1ᵀ)), hz]
      simp
    change trace _ ≤ trace _ + trace _
    rw [e, ← OMA_Helpers.pyth _ _ _ _ h21]
    exact OMA_Helpers.proj_le P _ hPt hPP
  · intro h0
    rw [h0] at key
    simp only [Matrix.zero_mul, sub_zero] at key
    rw [sub_eq_zero.mp key, hz]
