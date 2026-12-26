import OMAStatements.S_mo_288796

open OMA.S_mo_288796

theorem OMA.solution : type_of% @OMA.S_mo_288796.main := by
  refine ⟨⟨{
    toFun := fun x => x.1
    invFun := fun z => ⟨z, rfl⟩
    left_inv := fun x => by ext; rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
  }⟩, ⟨{
    toFun := fun x => x.1
    invFun := fun z => ⟨z, rfl⟩
    left_inv := fun x => by ext <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
  }⟩, ⟨{
    toFun := fun x => x.1.1
    invFun := fun a => ⟨(a, 0), by simp [symSubgroup, conjInv]⟩
    left_inv := fun ⟨⟨a, b⟩, h⟩ => by
      have hb : -b = b := congrArg Prod.snd h
      ext
      · rfl
      · dsimp; omega
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
  }⟩, ⟨{
    toFun := fun M => (M.1 0 0, M.1 0 1, M.1 1 1)
    invFun := fun t => ⟨!![t.1, t.2.1; t.2.1, t.2.2], by
      change (!![t.1, t.2.1; t.2.1, t.2.2]).transpose = _
      ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
    left_inv := fun ⟨M, h⟩ => by
      have h10 : M 0 1 = M 1 0 := congrFun (congrFun h 1) 0
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10]
    right_inv := fun ⟨a, b, c⟩ => by simp
    map_add' := fun _ _ => by simp
  }⟩⟩
