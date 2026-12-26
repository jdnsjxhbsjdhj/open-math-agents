import OMAStatements.S_mo_285518

open OMA.S_mo_285518

theorem OMA.solution : type_of% @OMA.S_mo_285518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V α B I h x y path
    induction path with
    | rel x y hxy => exact h x y hxy
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro V B rho h n x y path
    induction path with
    | refl x => simp
    | @up n x y z step _ ih =>
      have hr := h x y step
      rcases ih with ⟨hb, hp⟩
      have bounds := abs_le.mp hb
      constructor
      · apply abs_le.mpr
        push_cast
        omega
      · push_cast
        omega
    | @down n x y z step _ ih =>
      have hr := h y x step
      rcases ih with ⟨hb, hp⟩
      have bounds := abs_le.mp hb
      constructor
      · apply abs_le.mpr
        push_cast
        omega
      · push_cast
        omega
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · cases s
      simp [blPt, bdPt]
    · cases s
      simp [blPt, bdPt]
    · intro hs
      have hk := congrArg SurfInv.K2 hs
      change s.K2 - 1 = s.K2 at hk
      omega
  · intro steps s
    induction steps generalizing s with
    | nil => simp [applySteps]
    | cons b rest ih =>
      cases b with
      | false =>
        obtain ⟨he, hc, hr, _, hn, hp⟩ := ih (bdPt s)
        simp only [applySteps, List.count_cons, List.length_cons]
        simp
        dsimp only [bdPt] at he hc hr hn hp ⊢
        push_cast
        refine ⟨?_, hc, ?_, ?_, ?_, ?_⟩ <;> omega
      | true =>
        obtain ⟨he, hc, hr, _, hn, hp⟩ := ih (blPt s)
        simp only [applySteps, List.count_cons, List.length_cons]
        simp
        dsimp only [blPt] at he hc hr hn hp ⊢
        push_cast
        refine ⟨?_, hc, ?_, ?_, ?_, ?_⟩ <;> omega
