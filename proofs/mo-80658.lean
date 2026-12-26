import OMAStatements.S_mo_80658

theorem OMA.solution : type_of% @OMA.S_mo_80658.main := by
  intro K _ act sameOrbit
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [act]
  · intro ⟨a, b⟩ ⟨a', b'⟩ hp hq
    constructor
    · rintro ⟨⟨t1, t2⟩, heq⟩
      simp only [act, Prod.mk.injEq] at heq
      rw [← heq.1, ← heq.2]
      ring
    · intro hdet
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb0 => hp (Prod.ext ha hb0)
        have ha' : a' = 0 := by
          rw [ha, zero_mul] at hdet
          exact (mul_eq_zero.mp hdet.symm).resolve_left hb
        have hb' : b' ≠ 0 := fun hb'0 => hq (Prod.ext ha' hb'0)
        refine ⟨(1, Units.mk0 (b' * b⁻¹) (mul_ne_zero hb' (inv_ne_zero hb))), ?_⟩
        simp only [act, inv_one, mul_one, Units.val_mk0, Prod.mk.injEq]
        refine ⟨by rw [ha, mul_zero, ha'], ?_⟩
        rw [mul_assoc, inv_mul_cancel₀ hb, mul_one]
      · have ha' : a' ≠ 0 := by
          intro ha'0
          rw [ha'0, mul_zero] at hdet
          have hb'0 : b' = 0 := (mul_eq_zero.mp hdet).resolve_left ha
          exact hq (Prod.ext ha'0 hb'0)
        refine ⟨(1, Units.mk0 (a' * a⁻¹) (mul_ne_zero ha' (inv_ne_zero ha))), ?_⟩
        simp only [act, inv_one, mul_one, Units.val_mk0, Prod.mk.injEq]
        refine ⟨by rw [mul_assoc, inv_mul_cancel₀ ha, mul_one], ?_⟩
        calc a' * a⁻¹ * b = a⁻¹ * (b * a') := by ring
          _ = a⁻¹ * (a * b') := by
            have hd : b * a' = a * b' := by simpa using hdet.symm
            rw [hd]
          _ = b' * (a⁻¹ * a) := by ring
          _ = b' := by rw [inv_mul_cancel₀ ha, mul_one]
  · intro lam mu
    constructor
    · rintro ⟨⟨t1, t2⟩, heq⟩
      simp only [act, mul_one, Prod.mk.injEq] at heq
      rw [heq.1, one_mul] at heq
      exact heq.2
    · rintro rfl
      exact ⟨(1, 1), by simp [act]⟩
  · intro ⟨a, b⟩ ⟨a', b'⟩
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · exact Or.inl (Prod.ext ha hb)
        · right
          exact Prod.ext ((mul_eq_zero.mp h3).resolve_left hb)
            ((mul_eq_zero.mp h4).resolve_left hb)
      · right
        exact Prod.ext ((mul_eq_zero.mp h1).resolve_left ha)
          ((mul_eq_zero.mp h2).resolve_left ha)
    · rintro (h | h) <;> (rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2])
  · intro lam ⟨a', b'⟩
    constructor
    · rintro ⟨h1, h2, _, _⟩
      exact Prod.ext (by simpa using h1) (by simpa using h2)
    · intro h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      simp [h1, h2]
