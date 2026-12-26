import OMAStatements.S_mo_361463

theorem OMA.solution : type_of% @OMA.S_mo_361463.main := by
  intro G X Y _ _ _ _ π L C Z cont equiv hc hz dense inj
  refine ⟨?_, ?_, ?_⟩
  · have e : Set.EqOn (L 1) id {y | π y ∉ C} := by
      intro y hy
      exact (inj y (L 1 y) hy (by rw [equiv, one_smul])).symm
    exact fun y => e.closure (cont 1) continuous_id (dense y)
  · intro g h
    have e : Set.EqOn (L g ∘ L h) (L (g*h)) {y | π y ∉ C} := by
      intro y hy
      apply inj
      · simpa only [Function.comp_apply, equiv, hc] using (show π y ∉ C from hy)
      · simp only [Function.comp_apply, equiv, mul_smul]
    exact fun y => e.closure ((cont g).comp (cont h)) (cont _) (dense y)
  · intro g
    apply Set.MapsTo.closure _ (cont g)
    intro y hy
    change π (L g y) ∈ Z ∧ π (L g y) ∉ C
    rw [equiv, hc]
    exact ⟨hz g _ hy.1, hy.2⟩
