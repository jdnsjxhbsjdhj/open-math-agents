import OMAStatements.S_mo_286171

theorem OMA.solution : type_of% @OMA.S_mo_286171.main := by
  intro K X Y Z _ _ _ _ _ _ u v c hu hud hv hvd h
  have us : u.Surjective := Set.range_eq_univ.mp ((Set.finite_range u).isClosed.closure_eq.symm.trans hud.closure_range)
  have vs : v.Surjective := Set.range_eq_univ.mp ((Set.finite_range v).isClosed.closure_eq.symm.trans hvd.closure_range)
  have := Finite.of_surjective u us
  have := Finite.of_surjective v vs
  exact ⟨⟨.ofBijective c ⟨vs.forall₂.2 fun f g hab => congrArg v (funext fun k => hu (by rw [← h, ← h, hab])), fun g => by
      choose f hf using fun k => us (g k)
      exact ⟨v f, funext fun k => (h f k).trans (hf k)⟩⟩, continuous_of_discreteTopology, continuous_of_discreteTopology⟩, rfl⟩
