import OMAStatements.S_mo_471584

open OMA.S_mo_471584

theorem OMA.solution : type_of% @OMA.S_mo_471584.main := by
  intro G M _ _ _ _ L
  refine ⟨by unfold OrbitSub; infer_instance, ?_, ?_⟩
  · rintro ⟨S, g, hg⟩ m n hm hn
    apply (hg _).mpr
    rw [smul_sub]
    exact L.sub_mem ((hg _).mp hm) ((hg _).mp hn)
  · intro T _ F orbit equiv
    refine ⟨fun t => ⟨F t, orbit t⟩, ⟨fun _ => rfl, equiv⟩, ?_⟩
    intro f hf
    funext t
    exact Subtype.ext (hf.1 t)
