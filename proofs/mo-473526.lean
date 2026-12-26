import OMAStatements.S_mo_473526

theorem OMA.solution : type_of% @OMA.S_mo_473526.main := by
  intro P L _ _ f hf
  refine ⟨fun S => ⨆ x : S, f x, ?_, ?_, ?_⟩
  · intro x
    exact le_antisymm (iSup_le fun y => hf y.property)
      (le_iSup (fun y : Set.Iic x => f y) ⟨x,le_rfl⟩)
  · intro ι s
    apply le_antisymm
    · refine iSup_le fun x => ?_
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp x.property
      exact le_iSup_of_le i (le_iSup (fun y : s i => f y) ⟨x.val,hi⟩)
    · refine iSup_le fun i => iSup_le fun x => ?_
      exact le_iSup (fun y : (⋃ j, s j) => f y) ⟨x.val,Set.mem_iUnion.mpr ⟨i,x.property⟩⟩
  · intro H hp hu S hs
    have e : (⋃ x : S, Set.Iic (x : P)) = S := by
      ext y
      rw [Set.mem_iUnion]
      exact ⟨fun ⟨x,h⟩ => hs h x.property, fun h => ⟨⟨y,h⟩,le_rfl⟩⟩
    have h := hu S (fun x => Set.Iic x.val)
    rw [e] at h
    simpa only [hp] using h
