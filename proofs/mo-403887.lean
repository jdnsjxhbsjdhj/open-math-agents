import OMAStatements.S_mo_403887

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_403887.main := by
  refine ⟨fun V _ a b f g η θ => (FreeBicategory.locally_thin f g).elim η θ, ?_⟩
  intro V _ C _ F a b f g η θ
  rw [(FreeBicategory.locally_thin f g).elim η θ]
