import OMAStatements.S_mo_286193

open OMA.S_mo_286193

theorem OMA.solution : type_of% @OMA.S_mo_286193.main := by
  intro k G _ _ K
  refine ⟨?_, ?_, ?_⟩
  · intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simpa only [map_add, hx, hy]
    | single g a => simp [MonoidAlgebra.antipode_single]
  · simp
  · intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simpa only [MonoidAlgebra.mapDomain_add, map_add, hx, hy]
    | single g a => simp [MonoidAlgebra.antipode_single]
