import OMAStatements.S_mo_470459

open OMA.S_mo_470459

theorem OMA.solution : type_of% @OMA.S_mo_470459.main := by
  intro A B C _ _ _ i δ s inj exactness sectionLaw
  have zero (a : A) : δ (i a) = 0 := (exactness _).mpr ⟨a, rfl⟩
  constructor
  · rintro ⟨a,c⟩ ⟨b,d⟩ h
    change i a + s c = i b + s d at h
    have e := congrArg δ h
    simp only [map_add, zero, sectionLaw, zero_add] at e
    subst d
    exact Prod.ext (inj (add_right_cancel h)) rfl
  · intro b
    obtain ⟨a, ha⟩ := (exactness (b - s (δ b))).mp (by rw [map_sub, sectionLaw, sub_self])
    exact ⟨(a, δ b), by change i a + s (δ b) = b; rw [ha, sub_add_cancel]⟩
