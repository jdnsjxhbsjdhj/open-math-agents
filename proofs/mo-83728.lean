import OMAStatements.S_mo_83728

-- Credit: @pankajarm

-- Prove the one-ideal, one-sign statement, then convert the triple product to it.

theorem OMA.solution : type_of% @OMA.S_mo_83728.main := by
  intro R K _ _ _ _ _ _ _ I₁ I₂ I₃ s₁ s₂ s₃
  have e (s : ℤˣ) (I : FractionalIdeal (nonZeroDivisors R) K) : I ≤ 1 ∧ ((s : ℤ) : ℚ) * FractionalIdeal.absNorm I = 1 ↔ I = 1 ∧ s = 1 := by
    refine ⟨fun ⟨hle, h⟩ => ?_, fun ⟨h1, h2⟩ => by simp [h1, h2]⟩
    obtain ⟨J, rfl⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
    rw [FractionalIdeal.coeIdeal_absNorm] at h
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp at h; simp [h]
    · simp at h; linarith [h, (Nat.cast_nonneg _ : (0:ℚ) ≤ Ideal.absNorm J)]
  convert e (s₁ * s₂ * s₃) (I₁ * I₂ * I₃) using 3
  simp; ring
