import OMAStatements.S_mo_419101

open OMA.S_mo_419101

theorem OMA.solution : type_of% @OMA.S_mo_419101.main := by
  intro I E L mapL X
  refine ⟨{
    toFun := fun a => ⟨fun n i j e => a.arrow i j e n, fun n i => a.loop i n,
      fun n i j e x => a.square i j e n x⟩
    invFun := fun b => ⟨fun i n => b.loop n i, fun i j e n => b.arrow n i j e,
      fun i j e n x => b.square n i j e x⟩
    left_inv := fun a => by cases a; rfl
    right_inv := fun b => by cases b; rfl
  }⟩
