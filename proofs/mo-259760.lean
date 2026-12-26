import OMAStatements.S_mo_259760

open OMA.S_mo_259760

theorem OMA.solution : type_of% @OMA.S_mo_259760.main := by
  intro V W _ _ _ _ P hw hv
  refine ⟨fun x => sub_self _, ?_, ?_⟩
  · intro x h
    apply Prod.ext
    · apply hv
      intro w
      simpa [omega] using h (0, w)
    · apply hw
      intro v
      simpa [omega] using h (v, 0)
  · intro S hs x y
    simp only [omega, map_add, LinearMap.add_apply]
    rw [hs x.1 y.1]
    ring
