import OMAStatements.S_mo_376600
import Mathlib

open OMA.S_mo_376600

theorem OMA.solution : type_of% @OMA.S_mo_376600.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Seifert matrix congruence invariance
    intro R _ n V P t hdet
    dsimp only
    have htr : (P.transpose * V * P).transpose = P.transpose * V.transpose * P := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have hadd : P.transpose * V * P + (P.transpose * V * P).transpose =
        P.transpose * (V + V.transpose) * P := by
      rw [htr, Matrix.mul_add, Matrix.add_mul]
    have hsub : P.transpose * V * P - (P.transpose * V * P).transpose =
        P.transpose * (V - V.transpose) * P := by
      rw [htr, Matrix.mul_sub, Matrix.sub_mul]
    have hsub_t : P.transpose * V * P - t • (P.transpose * V * P).transpose =
        P.transpose * (V - t • V.transpose) * P := by
      rw [htr, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hdet_cong : ∀ M : Matrix (Fin n) (Fin n) R,
        (P.transpose * M * P).det = M.det := fun M => by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      calc P.det * M.det * P.det = P.det ^ 2 * M.det := by ring
        _ = 1 * M.det := by rw [hdet]
        _ = M.det := one_mul _
    exact ⟨hadd, hsub, by rw [hadd, hdet_cong], by rw [hsub_t, hdet_cong]⟩
  · -- (2) Genus-1 2x2 Seifert matrix invariants
    intro m n
    refine ⟨?_, ?_, ⟨2 * m * n - 1, by ring⟩⟩
    · simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.transpose_apply]; simp [seifert2]
    · simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.transpose_apply]; simp [seifert2]; ring
  · -- (3) Palindromic symmetry of Alexander polynomial
    intro m n t ht
    dsimp only
    exact ⟨by field_simp [ht]; ring, by ring, by ring⟩
  · -- (4) Handle addition lowers Euler characteristic by 2
    intro g b
    unfold surfChi; push_cast; ring
  · -- (5) Framing difference invariance
    intro f k₁ k₂
    exact ⟨by omega, by ring⟩
