import OMAStatements.S_mo_257346

open OMA.S_mo_257346

theorem OMA.solution : type_of% @OMA.S_mo_257346.main := by
  refine ⟨fun X hX => ?_, ?_⟩
  · have h : Cardinal.aleph0 ≤ Cardinal.mk X := Cardinal.infinite_iff.mp hX
    have h2 := Cardinal.mul_eq_self h
    rw [Cardinal.mul_def] at h2
    exact Cardinal.eq.mp h2
  · intro X _ p v w h
    obtain ⟨v', hv'⟩ := exists_ne v
    have hx := congrFun h (p (p (v, v'), w))
    simp only [tensor, Equiv.symm_apply_apply, id] at hx
    have h1 := (Prod.mk.inj (p.injective hx)).1
    have h2 := (Prod.mk.inj (p.injective h1)).2
    exact hv' h2.symm
