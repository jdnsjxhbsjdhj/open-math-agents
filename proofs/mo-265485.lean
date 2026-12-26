import OMAStatements.S_mo_265485

open OMA.S_mo_265485


theorem OMA.solution : type_of% @OMA.S_mo_265485.main := by
  intro K E O _ _ _ _ _ _ _ d f fd df
  have a : LinearMap.range d ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    exact fd x
  have b : LinearMap.range f ≤ LinearMap.ker d := by
    rintro _ ⟨y, rfl⟩
    exact df y
  have ha := Submodule.finrank_mono a
  have hb := Submodule.finrank_mono b
  have hd := d.finrank_range_add_finrank_ker
  have hf := f.finrank_range_add_finrank_ker
  dsimp only
  omega
