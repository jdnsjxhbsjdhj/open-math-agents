import OMAStatements.S_mo_333699

theorem OMA.solution : type_of% @OMA.S_mo_333699.main := by
  intro K V _ _ _ N hn
  have h : LinearMap.range N ≤ LinearMap.ker N := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun hn x
  refine ⟨⟨h,fun _ ha => ha,fun x => ⟨x,rfl⟩⟩,⟨N.quotKerEquivRange⟩,?_,?_⟩
  · intro hf
    have hre := N.finrank_range_add_finrank_ker
    have hle := Submodule.finrank_mono h
    exact ⟨hre,by omega⟩
  · intro W U _ hu hw hs ht
    refine ⟨le_antisymm (fun v hv => hs v hv) ?_, le_antisymm (fun v hv => hu v hv) (fun v hv => ht v hv)⟩
    rintro _ ⟨v,rfl⟩
    exact hw v
