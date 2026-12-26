import OMAStatements.S_mo_404712
import Mathlib

namespace OMA_Helpers
open Matrix OMA.S_mo_404712

theorem tr {n : ℕ} (i j : Fin n) (c : ℤ) :
    (transvection i j c)ᵀ = transvection j i c := by
  simp [transvection, transpose_single]

end OMA_Helpers

open Matrix OMA.S_mo_404712 in
theorem OMA.solution : type_of% @OMA.S_mo_404712.main := by
  refine ⟨?_, ?_⟩
  · intro n Q i j c hij
    have hdet : (handleSlide Q i j c).det = Q.det := by
      simp [handleSlide, det_mul, det_transvection_of_ne _ _ hij]
    refine ⟨?_, hdet, ?_, ?_, ?_⟩
    · intro h
      simp only [IsSymm, handleSlide, transpose_mul, transpose_transpose, h.eq, Matrix.mul_assoc]
    · rw [hdet]; exact id
    · intro h he k
      unfold handleSlide
      rw [OMA_Helpers.tr]
      by_cases hk : k = j
      · subst hk
        rw [mul_transvection_apply_same, transvection_mul_apply_same,
          transvection_mul_apply_same, h.apply i k]
        obtain ⟨a, ha⟩ := he k
        obtain ⟨b, hb⟩ := he i
        rw [ha, hb]
        exact ⟨a + c * Q i k + c * c * b, by ring⟩
      · rw [mul_transvection_apply_of_ne _ _ _ _ hk, transvection_mul_apply_of_ne _ _ _ _ hk]
        exact he k
    · unfold handleSlide
      rw [OMA_Helpers.tr, OMA_Helpers.tr]
      have h1 : transvection j i (-c) * transvection j i c = 1 := by
        rw [transvection_mul_transvection_same _ _ hij.symm]; simp
      have h2 : transvection i j c * transvection i j (-c) = 1 := by
        rw [transvection_mul_transvection_same _ _ hij]; simp
      calc _ = (transvection j i (-c) * transvection j i c) * Q *
            (transvection i j c * transvection i j (-c)) := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
  · intro n Q ε hε
    have hdet : (stabilize Q ε).det = Q.det * ε := by
      simp [stabilize, det_fromBlocks_zero₂₁]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      simp only [IsSymm, stabilize, fromBlocks_transpose, h.eq, transpose_zero,
        diagonal_transpose]
    · rw [hdet]
      rcases hε with rfl | rfl <;> simp
    · rw [hdet]
      intro h
      refine h.mul ?_
      rcases hε with rfl | rfl <;> simp
    · intro h
      have := h (Sum.inr 0)
      rcases hε with rfl | rfl <;> simp [stabilize] at this
