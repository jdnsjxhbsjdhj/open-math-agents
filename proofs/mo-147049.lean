import OMAStatements.S_mo_147049

open OMA.S_mo_147049

theorem OMA.solution : type_of% @OMA.S_mo_147049.main := by
  intro L _ _ loc mono down idem detect x hx
  constructor
  · rintro ⟨hne, hmin⟩
    refine ⟨x, ⟨hne, ?_⟩, hx, hne⟩
    intro y hy
    by_contra hn
    exact detect x y hx hy.le hn (hmin _ (idem y) (lt_of_le_of_lt (down y) hy))
  · rintro ⟨a, ha, rfl, hn⟩
    refine ⟨hn, ?_⟩
    intro y _ hy
    exact ha.2 y (lt_of_lt_of_le hy (down a))
