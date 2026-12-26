import OMAStatements.S_mo_267798

theorem OMA.solution : type_of% @OMA.S_mo_267798.main := by
  intro C D _ _ b B h d p hp chain sq hb hB ph
  have contract : ∀ r, p r = 0 → b r + B r = 0 → b (h r) + B (h r) = r := by
    intro r pr cr
    calc
        _ = (b (h r) + h (b r)) + (B (h r) + h (B r)) - h (b r + B r) := by
          rw [map_add]
          abel
        _ = r := by rw [hb r pr,hB r pr,cr,map_zero,add_zero,sub_zero]
  constructor
  · intro y hy
    obtain ⟨z,rfl⟩ := hp y
    have pr := (chain z).trans hy
    refine ⟨z - h (b z + B z),?_,?_⟩
    · rw [map_sub,ph _ pr,sub_zero]
    · rw [map_sub,map_sub,sub_add_sub_comm,contract _ pr (sq z),sub_self]
  intro x hx
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := hp y
    let r := x - (b z + B z)
    have pr : p r = 0 := by unfold r; rw [map_sub,chain,hy,sub_self]
    have cr : b r + B r = 0 := by
      unfold r
      rw [map_sub,map_sub,sub_add_sub_comm,hx,sq,sub_self]
    have hr := contract r pr cr
    refine ⟨z + h r,?_⟩
    rw [map_add,map_add,add_add_add_comm,hr]
    unfold r
    abel
  · rintro ⟨z,rfl⟩
    exact ⟨p z,(chain z).symm⟩
