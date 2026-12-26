import OMAStatements.S_mo_378035

theorem OMA.solution : type_of% @OMA.S_mo_378035.main := by
  intro R _ _ u mul c q
  have h : (2 : R) = 0 := by simpa using CharP.cast_eq_zero R 2
  refine ⟨fun _ _ e => congrArg Prod.fst e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simp [mul, c]
  · intro x
    simp [mul, c]
  · intro x y
    ext <;> simp only [mul] <;> ring
  · intro x y z
    ext <;> simp only [mul] <;> ring
  · simp [mul, q, c]
  · simp [mul, q, c]
  · intro x
    ext
    · simp only [mul, c]
      ring
    · change x.1*x.2 + x.2*x.1 = 0
      rw [mul_comm x.2, ← two_mul, h, zero_mul]
