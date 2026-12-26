import OMAStatements.S_mo_254019

open OMA.S_mo_254019

theorem OMA.solution : type_of% @OMA.S_mo_254019.main := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  let B : Matrix (Fin 3) (Fin 3) ℤ := ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  have ha : A.det = -1 := by rw [Matrix.det_fin_three] <;> decide
  have hb : B.det = 1 := by rw [Matrix.det_fin_three] <;> decide
  have av (v : Fin 3 → ℤ) : A.mulVec v = ![v 1, v 0, v 2] := by
    ext i
    fin_cases i <;> simp [A, Matrix.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have bv (v : Fin 3 → ℤ) : B.mulVec v = ![v 2, v 0, v 1] := by
    ext i
    fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have nav (v : Fin 3 → ℤ) : (-A).mulVec v = ![-v 1, -v 0, -v 2] := by
    rw [Matrix.neg_mulVec, av]
    ext i
    fin_cases i <;> rfl
  dsimp only
  change (A * A = 1 ∧ A.det = -1 ∧ A ≠ 1) ∧
    (B ^ 3 = 1 ∧ B.det = 1 ∧ B ≠ 1 ∧ B ^ 2 ≠ 1) ∧ _
  refine ⟨⟨?_, ha, ?_⟩, ⟨?_, hb, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
    norm_num [A, Matrix.one_apply] at hh
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
    norm_num [B, Matrix.one_apply] at hh
  · intro h
    have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M 0 0) h
    have hl : (B ^ 2) 0 0 = 0 := by decide
    change (B ^ 2) 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℤ) 0 0 at hh
    norm_num [hl, Matrix.one_apply] at hh
  · intro P hp h
    change P * A = B * P at h
    have hh := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, ha, hb] at hh
    have hz : P.det = 0 := by omega
    simpa [hz] using hp
  · change A.mulVec _ = _
    rw [av]
    decide
  · change B.mulVec _ = _
    rw [bv]
    decide
  · intro v
    change (A.mulVec v 0 = 0 ∧ _) ↔ _
    simp [av]
  · intro v
    change (B.mulVec v 0 = 0 ∧ _) ↔ _
    simp [bv]
  · intro w
    change (∃ v, (A.mulVec v 0, v 1, v 2) = w) ↔ _
    simp only [av, Matrix.cons_val_zero]
    constructor
    · rintro ⟨v, rfl⟩
      rfl
    · intro h
      exact ⟨![0, w.2.1, w.2.2], by ext <;> simp [h]⟩
  · intro w
    change (∃ v, (B.mulVec v 0, v 1, v 2) = w) ↔ _
    simp only [bv, Matrix.cons_val_zero]
    constructor
    · rintro ⟨v, rfl⟩
      rfl
    · intro h
      exact ⟨![0, w.2.1, w.2.2], by ext <;> simp [h]⟩
  · intro u v
    change A.mulVec u ⬝ᵥ (-A).mulVec v = _ ∧ B.mulVec u ⬝ᵥ B.mulVec v = _
    simp [av, bv, nav, dotProduct, Fin.sum_univ_succ]
    constructor <;> ring
  · norm_num
