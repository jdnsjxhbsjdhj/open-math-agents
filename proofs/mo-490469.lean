import OMAStatements.S_mo_490469

theorem OMA.solution : type_of% @OMA.S_mo_490469.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C
    refine ⟨{
      toFun := fun f =>
        { toFun := fun a =>
            { toFun := fun b => f.toFun a b
              map_pt := f.map_right_pt a }
          map_pt := by
            change OMA.S_mo_490469.PtdMap.mk (fun b => f.toFun A.pt b) _ =
                   OMA.S_mo_490469.PtdMap.mk (fun _ => C.pt) _
            congr 1
            funext b
            exact f.map_left_pt b }
      invFun := fun g =>
        { toFun := fun a b => (g.toFun a).toFun b
          map_left_pt := fun b => by
            have hg := congr_arg (fun h => h.toFun b) g.map_pt
            exact hg
          map_right_pt := fun a => (g.toFun a).map_pt }
      left_inv := fun f => by
        cases f
        rfl
      right_inv := fun g => by
        cases g
        rfl }⟩
  · intro A B C
    refine ⟨{
      toFun := fun f =>
        { toFun := fun b a => f.toFun a b
          map_left_pt := fun a => f.map_right_pt a
          map_right_pt := fun b => f.map_left_pt b }
      invFun := fun g =>
        { toFun := fun a b => g.toFun b a
          map_left_pt := fun b => g.map_right_pt b
          map_right_pt := fun a => g.map_left_pt a }
      left_inv := fun f => by
        cases f
        rfl
      right_inv := fun g => by
        cases g
        rfl }⟩
  · intro S T X
    refine ⟨{
      toFun :=
        { toFun := fun f =>
            { toFun := fun t =>
                { toFun := fun s => (f.toFun s).toFun t
                  map_pt := by
                    have hf := congr_arg (fun h => h.toFun t) f.map_pt
                    exact hf }
              map_pt := by
                change OMA.S_mo_490469.PtdMap.mk (fun s => (f.toFun s).toFun T.pt) _ =
                       OMA.S_mo_490469.PtdMap.mk (fun _ => X.pt) _
                congr 1
                funext s
                exact (f.toFun s).map_pt }
          map_pt := by
            congr 1 }
      invFun :=
        { toFun := fun g =>
            { toFun := fun s =>
                { toFun := fun t => (g.toFun t).toFun s
                  map_pt := by
                    have hg := congr_arg (fun h => h.toFun s) g.map_pt
                    exact hg }
              map_pt := by
                change OMA.S_mo_490469.PtdMap.mk (fun t => (g.toFun t).toFun S.pt) _ =
                       OMA.S_mo_490469.PtdMap.mk (fun _ => X.pt) _
                congr 1
                funext t
                exact (g.toFun t).map_pt }
          map_pt := by
            congr 1 }
      left_inv := fun f => by
        cases f
        rfl
      right_inv := fun g => by
        cases g
        rfl }⟩
  · intro S T E n
    exact ⟨OMA.S_mo_490469.ptdEquivTrans
      (E.equivS n n)
      (OMA.S_mo_490469.loopEquiv S (E.equivT (n + 1) n))⟩
  · intro S E n
    exact ⟨E.equiv n⟩
