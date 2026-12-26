import OMAStatements.S_mo_385437

open OMA.S_mo_385437

theorem OMA.solution : type_of% @OMA.S_mo_385437.main := by
  intro X I K _ s a h k hk ha hn sep x y
  have hz (z : X) : (∀ i, s z ^ k * h z i = 0) ↔ s z = 0 := by
    obtain ⟨i,hi⟩ := hn z
    constructor
    · intro e
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp (e i)).resolve_right hi)
    · intro e i
      simp [e, zero_pow hk.ne']
  constructor
  · rintro ⟨c,hc,_,e⟩
    have iff : s x = 0 ↔ s y = 0 := by
      rw [← hz x, ← hz y]
      simp_rw [e, mul_eq_zero, hc, false_or]
    by_cases hx : s x = 0
    · exact Or.inr ⟨hx, iff.mp hx⟩
    have hy := mt iff.mpr hx
    left
    apply sep x y (c * s y ^ k / s x ^ k) (by positivity)
    intro i
    field_simp
    linear_combination e i
  · rintro (rfl | ⟨hx,hy⟩)
    · exact ⟨1,one_ne_zero,by simp,by simp⟩
    · exact ⟨a x / a y, div_ne_zero (ha x hx) (ha y hy),
        (div_mul_cancel₀ _ (ha y hy)).symm, by simp [hx,hy,zero_pow hk.ne']⟩
