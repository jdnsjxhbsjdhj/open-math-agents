import OMAStatements.S_mo_229258

-- Over a field the map of the tensor of two subspaces is injective by flatness; the weights are checked on pure tensors.
theorem OMA.solution : type_of% @OMA.S_mo_229258.main := by
  refine fun _ _ _ _ _ _ _ _ _ _ => ⟨by simp [LinearMap.finrank_range_of_inj, Module.Flat.tensorProduct_mapIncl_injective_of_right], ?_⟩
  rintro _ ⟨w, rfl⟩ h
  induction w with
  | tmul x y => simp [x.2 h, y.2 h, TensorProduct.smul_tmul]
  | _ => simp_all
