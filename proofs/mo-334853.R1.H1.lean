import OMAReductions.R_mo_334853_R1


theorem OMA.solution : OMA.R_mo_334853_R1.H1 := by
  intro n V _ _ v hli hspan
  let b : Module.Basis (Fin n) ℚ V := Module.Basis.mk hli hspan
  calc Module.rank ℚ V = Cardinal.mk (Fin n) := b.mk_eq_rank''.symm
    _ = (n : Cardinal) := Cardinal.mk_fin n
