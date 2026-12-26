import OMAStatements.S_mo_431034

open OMA.S_mo_431034

theorem OMA.solution : type_of% @OMA.S_mo_431034.main := by
  intro I D _ _ v P U hv hu
  constructor
  · intro z
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨b, rfl⟩ := hv a
    exact ⟨b, rfl⟩
  · intro x y
    rw [eq_comm, QuotientAddGroup.eq]
    constructor
    · rintro ⟨p, hp, he⟩
      refine ⟨p, hp, x - y - p, (hu _).mpr ?_, by abel⟩
      rw [map_sub, map_sub, he]
      abel
    · rintro ⟨p, hp, u, hu', rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [map_add, map_add, (hu u).mp hu']
      abel
