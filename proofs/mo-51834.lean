import OMAStatements.S_mo_51834

open OMA.S_mo_51834

theorem OMA.solution : type_of% @OMA.S_mo_51834.main := by
  intro U E L hmono htrans hchoice
  have mono : ∀ n m, n ≤ m → ∀ x, L n x → L m x := by
    intro n m h
    induction h with
    | refl => exact fun x hx => hx
    | step _ ih => exact fun x hx => hmono _ _ (ih x hx)
  constructor
  · rintro F ⟨⟨n, hF⟩, hne, hdisj⟩
    obtain ⟨C, hC, htr, hsub⟩ := hchoice n F ⟨hF, hne, hdisj⟩
    refine ⟨C, ⟨_, hC⟩, ?_, hsub⟩
    intro X _ hXF
    have hX : L (n + 1) X := htrans _ _ _ hXF (hmono _ _ hF)
    obtain ⟨z, ⟨hz, hzX, hzC⟩, huniq⟩ := htr X hX hXF
    refine ⟨z, ⟨⟨_, hz⟩, hzX, hzC⟩, ?_⟩
    rintro w ⟨_, hwX, hwC⟩
    exact huniq w ⟨htrans _ _ _ hwX hX, hwX, hwC⟩
  · intro n hunion hsubsets F hF
    obtain ⟨C, hC, htr, hsub⟩ := hchoice n F hF
    obtain ⟨u, hu, hmem⟩ := hunion F hF.1
    have hCn : L n C := by
      refine hsubsets C u hC hu ?_
      intro z hz
      obtain ⟨X, hXF, hzX⟩ := hsub z hz
      exact hmem X z hXF hzX
    refine ⟨C, hCn, ?_, hsub⟩
    intro X hX hXF
    obtain ⟨z, ⟨_, hzX, hzC⟩, huniq⟩ := htr X (hmono _ _ hX) hXF
    refine ⟨z, ⟨htrans _ _ _ hzX hX, hzX, hzC⟩, ?_⟩
    rintro w ⟨hw, hwX, hwC⟩
    exact huniq w ⟨hmono _ _ hw, hwX, hwC⟩
