import OMAStatements.S_mo_33585

theorem OMA.solution : type_of% @OMA.S_mo_33585.main := by
  intro k _ O H _ _ T A
  refine ⟨{
    piece := fun a b n => A.piece a b (n : ZMod 2)
    unit_mem := fun a => by simpa only [Int.cast_zero] using A.unit_mem a
    mul_mem := fun hy hx => by simpa only [Int.cast_add] using A.mul_mem hy hx
    d_mem := fun hx => by simpa only [Int.cast_add, Int.cast_one] using A.d_mem hx
    leib := fun x hy => A.leib x hy
  }, fun _ _ _ => rfl⟩
