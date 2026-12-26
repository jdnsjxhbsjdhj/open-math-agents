import OMAStatements.S_mo_275200

/-!
Source: https://mathoverflow.net/questions/275200
Credit: @Kay0k1

Peripheral criterion for ideal points with nonzero integral translation character.
In meridian-longitude coordinates, compute every primitive kernel slope when
the longitude has zero translation, and characterize absence of longitudinal
slopes across a family. This obstructs Seifert surfaces but does not infer a
single boundary component from slope or construct the tree actions.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_275200.main := by
  intro I m l hm
  have unit (b : ℤ) (h : IsCoprime 0 b) : IsUnit b := by
    obtain ⟨x,y,h⟩ := h
    simp only [mul_zero, zero_add] at h
    exact isUnit_of_mul_isUnit_right (show IsUnit (y*b) by rw [h]; exact isUnit_one)
  constructor
  · intro i h a b hab
    rw [h,mul_zero,add_zero,mul_eq_zero, or_iff_left ((hm i).resolve_right (by simp [h]))]
    exact ⟨fun e => ⟨e,unit b (e ▸ hab)⟩, And.left⟩
  · constructor
    · intro h i hl
      exact h ⟨i,0,1,⟨0,1,by simp⟩,rfl,by simp [hl]⟩
    · rintro h ⟨i,_,b,hb,rfl,he⟩
      exact (mul_ne_zero (unit b hb).ne_zero (h i)) (by simpa using he)
