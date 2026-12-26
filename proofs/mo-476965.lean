import OMAStatements.S_mo_476965
open Matrix Polynomial
lemma k (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (T : R) :
    det (1 - T • A) = 1 - A.trace * T + A.det * T ^ 2 := by
  simp [det_fin_two, trace_fin_two]
  ring
theorem OMA.solution : type_of% @OMA.S_mo_476965.main := by
  refine ⟨k, fun K _ A B h => ?_, fun R _ m n A B T => ?_, fun K _ S a b q T hT h p hp hS => mul_right_cancel₀ hT (by linear_combination -h p hp hS)⟩
  · rw [k, k] at h
    have ht : ∀ M : Matrix (Fin 2) (Fin 2) K, (M.map C).trace = C M.trace := by
      simp [trace_fin_two]
    have hd : ∀ M : Matrix (Fin 2) (Fin 2) K, (M.map C).det = C M.det := by
      simp [det_fin_two]
    rw [ht, ht, hd, hd] at h
    have h1 := congrArg (coeff · 1) h
    have h2 := congrArg (coeff · 2) h
    simp [coeff_one, coeff_X_pow] at h1 h2
    exact ⟨h1, h2⟩
  · have : (1 : Matrix (Fin m ⊕ Fin n) _ R) - T • fromBlocks A 0 0 B = fromBlocks (1 - T • A) 0 0 (1 - T • B) := by
      rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [this, det_fromBlocks_zero₂₁]
