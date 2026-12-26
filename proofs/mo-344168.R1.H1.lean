import OMAReductions.R_mo_344168_R1

open OMA.S_mo_344168

theorem OMA.solution : OMA.R_mo_344168_R1.H1 := by
  intro A _ n
  exact ⟨(elementary A n).one_mem, fun _ htr => Subgroup.subset_closure htr⟩
