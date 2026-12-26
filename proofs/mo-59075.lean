import OMAStatements.S_mo_59075
open Set

-- A measurable set in the product depends on a countable set I of coordinates only. The function
-- that is 0 on I and 1 elsewhere agrees with 0 on I, so it would equal 0, forcing I = ℝ.
theorem OMA.solution : type_of% @OMA.S_mo_59075.main := ⟨isClosed_singleton, fun h => by
  classical
  have ⟨I, t, c, h⟩ := MeasureTheory.MeasurableSet.eq_preimage_restrict_countable h
  exact not_countable_univ (c.mono fun x _ => by simpa [piecewise] using congrFun ((Set.ext_iff.1 h (I.piecewise (fun _ => 0) fun _ => 1)).2 (by simpa using h.subset rfl)) x)⟩
