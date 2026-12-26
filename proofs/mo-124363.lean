import OMAStatements.S_mo_124363

open OMA.S_mo_124363

theorem OMA.solution : type_of% @OMA.S_mo_124363.main := by
  intro m B C D E h
  have hi : Function.Injective (B.prod C) := by
    intro x y he
    have hb : B x = B y := congrArg Prod.fst he
    have hc : C x = C y := congrArg Prod.snd he
    apply h
    simp only [hb, hc]
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  simp [Module.finrank_prod] at hr
  omega
