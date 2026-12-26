import OMAStatements.S_mo_109287

open OMA.S_mo_109287

theorem OMA.solution : type_of% @OMA.S_mo_109287.main := by
  intro R _ _ D H hD hH hHDH
  dsimp only
  let A := 1 + H
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hA : A * A = 1 := by
    calc
      A * A = 1 + (2 : R) * H + H * H := by
        dsimp [A]
        noncomm_ring
      _ = 1 := by simp [h2, hH]
  have hE : D + H * D + D * H = A * D * A := by
    calc
      _ = D + H * D + D * H + H * D * H := by rw [hHDH, add_zero]
      _ = A * D * A := by
        dsimp [A]
        noncomm_ring
  change A * A = 1 ∧ A * D = _ * A ∧ _ = 0
  rw [hE]
  refine ⟨hA, ?_, ?_⟩
  · rw [mul_assoc (A * D) A A, hA, mul_one]
  · calc
      (A * D * A) * (A * D * A) = A * (D * ((A * A) * D)) * A := by
        simp only [mul_assoc]
      _ = 0 := by simp [hA, hD]
