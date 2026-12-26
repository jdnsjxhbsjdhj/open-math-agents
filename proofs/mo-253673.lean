import OMAStatements.S_mo_253673

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_253673.main := by
  have hJ_trans : ∀ n, (OMA.S_mo_253673.J n)ᵀ = -OMA.S_mo_253673.J n := by
    intro n
    simp [OMA.S_mo_253673.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  have hJ_det : ∀ n, (OMA.S_mo_253673.J n).det = 1 := by
    intro n
    have hfac : OMA.S_mo_253673.J n =
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℤ) 1 0 1 *
        Matrix.fromBlocks 1 0 (-1) 1 *
        Matrix.fromBlocks 1 1 0 1 := by
      simp [OMA.S_mo_253673.J, Matrix.fromBlocks_multiply]
    rw [hfac, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
    simp
  have hdiag : ∀ (m : ℕ) (d : Fin m → ℤ),
      (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal d)
        (-Matrix.diagonal d) 0).det = (∏ i : Fin m, d i) ^ 2 := by
    intro m d
    have hmul : Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℤ) (Matrix.diagonal d)
        (-Matrix.diagonal d) 0 =
        OMA.S_mo_253673.J m *
        Matrix.fromBlocks (Matrix.diagonal d) 0 0 (Matrix.diagonal d) := by
      rw [OMA.S_mo_253673.J, Matrix.fromBlocks_multiply]
      simp
    rw [hmul, Matrix.det_mul, hJ_det m, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    ring
  have hcomp : ∀ {m g : ℕ} (P : Matrix (Fin m ⊕ Fin m) (Fin g ⊕ Fin g) ℤ),
      (OMA.S_mo_253673.inducedForm P)ᵀ = -OMA.S_mo_253673.inducedForm P ∧
      (OMA.S_mo_253673.compMap P).det = (OMA.S_mo_253673.inducedForm P).det := by
    intro m g P
    refine ⟨?_, ?_⟩
    · simp [OMA.S_mo_253673.inducedForm, Matrix.transpose_mul, hJ_trans g, Matrix.mul_assoc]
    · simp [OMA.S_mo_253673.compMap, Matrix.det_mul, Matrix.det_transpose, hJ_det m]
  refine ⟨fun n => ⟨hJ_trans n, hJ_det n⟩, @hcomp, ?_, ?_, hdiag⟩
  · intro g P
    rw [(hcomp P).2]
    simp [OMA.S_mo_253673.inducedForm, Matrix.det_mul, Matrix.det_transpose, hJ_det g]
    ring
  · intro g P
    rw [(hcomp P).2]
    have hskew := (hcomp P).1
    have hmat : OMA.S_mo_253673.inducedForm P =
        Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℤ)
          (Matrix.diagonal fun _ : Fin 1 => OMA.S_mo_253673.inducedForm P (Sum.inl 0) (Sum.inr 0))
          (-Matrix.diagonal fun _ : Fin 1 => OMA.S_mo_253673.inducedForm P (Sum.inl 0) (Sum.inr 0))
          0 := by
      ext (i | i) (j | j)
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        have h := congr_fun (congr_fun hskew (Sum.inl 0)) (Sum.inl 0)
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
        omega
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        simp
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        have h := congr_fun (congr_fun hskew (Sum.inl 0)) (Sum.inr 0)
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        simp [h]
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        have h := congr_fun (congr_fun hskew (Sum.inr 0)) (Sum.inr 0)
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        omega
    rw [hmat, hdiag 1]
    simp
