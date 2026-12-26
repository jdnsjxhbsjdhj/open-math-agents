import OMAStatements.S_mo_511359
import Mathlib

open OMA.S_mo_511359

theorem OMA.solution : type_of% @OMA.S_mo_511359.main := by
  have hJt : ∀ n : ℕ, (stdJ n).transpose = -stdJ n := fun n => by
    unfold stdJ
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  have hJ2 : ∀ n : ℕ, stdJ n * stdJ n = -1 := fun n => by
    unfold stdJ
    rw [Matrix.fromBlocks_multiply]
    simp only [mul_zero, zero_mul, mul_neg, neg_mul, mul_one, add_zero, zero_add, neg_zero]
    rw [show Matrix.fromBlocks (-(1 : Matrix (Fin n) (Fin n) ℂ)) 0 0 (-1) =
        -Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 0 1 by
          rw [Matrix.fromBlocks_neg]; simp,
        Matrix.fromBlocks_one]
  refine ⟨?_, ?_, fun n => ⟨hJt n, hJ2 n⟩, ?_⟩
  · -- (1) Inner automorphism homomorphism and center characterization
    intro G _ u v x
    constructor
    · group
    · constructor
      · intro h y
        have hy := h y
        calc u * y = (u * y * u⁻¹) * u := by group
          _ = y * u := by rw [hy]
      · intro h y
        rw [h y]; group
  · -- (2) Cech coboundary d^2 = 0
    intro I Z _ c i j k l
    unfold cδ2 cδ1
    abel
  · -- (4) Symplectic inverse S^{-1} = -J S^T J and (det S)^2 = 1
    intro n S hS
    have hL : (-(stdJ n * S.transpose * stdJ n)) * S = 1 := by
      calc (-(stdJ n * S.transpose * stdJ n)) * S
          = -(stdJ n * (S.transpose * stdJ n * S)) := by simp [Matrix.mul_assoc]
        _ = -(stdJ n * stdJ n) := by rw [hS]
        _ = -(-1) := by rw [hJ2 n]
        _ = 1 := neg_neg 1
    have hR : S * (-(stdJ n * S.transpose * stdJ n)) = 1 :=
      mul_eq_one_comm.mp hL
    have hdetJ : (stdJ n).det ≠ 0 := by
      intro h0
      have hd := congr_arg Matrix.det (hJ2 n)
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_neg, Matrix.det_one] at hd
      have hcard : Even (Fintype.card (Fin n ⊕ Fin n)) := ⟨n, by simp⟩
      rw [hcard.neg_one_pow] at hd
      norm_num at hd
    have hdetS : S.det ^ 2 = 1 := by
      have hd := congr_arg Matrix.det hS
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
      have h1 : (S.det ^ 2 - 1) * (stdJ n).det = 0 := by linear_combination hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdetJ)
    exact ⟨hL, hR, hdetS⟩
