import OMAStatements.S_mo_452201

open OMA.S_mo_452201

theorem OMA.solution : type_of% @OMA.S_mo_452201.main := by
  intro K _ k
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨u,v,e,hu,hv⟩ := h (Finsupp.single (0,-1) 1)
    have he := DFunLike.congr_fun e (0,-1)
    rw [Finsupp.single_eq_same, Finsupp.add_apply, hu 0 (-1) (by decide),
      hv 0 (-1) (by omega), add_zero] at he
    exact one_ne_zero he
  · intro hk f
    let u := f.filter (fun i => 0 ≤ i.2)
    refine ⟨u, f-u, by abel, ?_, ?_⟩
    · intro a b hb
      simp [u, Finsupp.filter_apply, not_le.mpr hb]
    · intro a b hb
      have h : 0 ≤ b := by omega
      simp [u, Finsupp.filter_apply, h]
