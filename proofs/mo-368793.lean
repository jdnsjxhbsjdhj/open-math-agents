import OMAStatements.S_mo_368793

-- Last part: the derivative kills both coordinate axes (composition with inl and inr), so L = 0 by ContinuousLinearMap.prod_ext.
open OMA.S_mo_368793 in
theorem OMA.solution : type_of% @OMA.S_mo_368793.main := by
  refine ⟨fun _ _ _ _ => by simp [omega]; ring, fun _ _ => analyticAt_const, fun _ _ => by simp [omega]; ring,
    fun _ _ hu => Prod.ext (by simpa [omega] using hu (0, 1)) (by simpa [omega] using hu (1, 0)), ?_⟩
  rintro (h | ⟨f, L, -, hL, hL0, hz⟩)
  · exact h.self_of_nhds (by simp [crossing])
  have k (e : ℂ →L[ℂ] P) (he : ∀ t, crossing (e t)) : L.comp e = 0 := by
    rw [← map_zero e] at hL hz
    exact (hL.comp 0 e.hasFDerivAt).unique ((hasFDerivAt_const 0 0).congr_of_eventuallyEq
      ((e.continuous.tendsto 0).eventually hz |>.mono fun t h => h.1 (he t)))
  exact hL0 (ContinuousLinearMap.prod_ext (k _ fun t => by simp [crossing]) (k _ fun t => by simp [crossing]))
