import OMAStatements.S_mo_343171

open OMA.S_mo_343171 FreeAbelianGroup

theorem OMA.solution : type_of% @OMA.S_mo_343171.main := by
  intro S
  constructor
  · intro X Y Z U V hY hZ e
    have h₁ : of X - of Y - of U ∈ relations S :=
      AddSubgroup.subset_closure (Or.inr ⟨X,Y,U,hY,rfl⟩)
    have h₂ : of X - of Z - of V ∈ relations S :=
      AddSubgroup.subset_closure (Or.inr ⟨X,Z,V,hZ,rfl⟩)
    have h₃ : of U - of V ∈ relations S :=
      AddSubgroup.subset_closure (Or.inl ⟨U,V,e,rfl⟩)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have h := (relations S).sub_mem ((relations S).sub_mem h₂ h₁) h₃
    rw [show of Y - of Z =
      (of X - of Z - of V) - (of X - of Y - of U) - (of U - of V) by abel]
    exact h
  · intro A _ μ hμ hcut
    let F := FreeAbelianGroup.lift μ
    have h : relations S ≤ F.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ (⟨X,Y,e,rfl⟩|⟨X,Y,U,c,rfl⟩)
      · change F (of X - of Y) = 0
        simp [F,hμ X Y e]
      · change F (of X - of Y - of U) = 0
        simp [F,hcut X Y U c]
    refine ⟨QuotientAddGroup.lift (relations S) F h, ?_⟩
    intro X
    exact FreeAbelianGroup.lift_apply_of μ X
