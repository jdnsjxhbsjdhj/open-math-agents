import OMAStatements.S_mo_495093

theorem OMA.solution : type_of% @OMA.S_mo_495093.main := by
  intro X M G
  refine ⟨fun g => ⟨rfl, G.id_comp g, rfl, rfl, G.comp_id g, rfl⟩,
    fun t => ⟨rfl, rfl, rfl, (G.comp_assoc t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2).symm, rfl, rfl⟩,
    fun g => ⟨G.comp_inv g, G.inv_comp g⟩⟩
