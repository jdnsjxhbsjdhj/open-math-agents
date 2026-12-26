import OMAStatements.S_mo_138451

open CategoryTheory OMA.S_mo_138451

theorem OMA.solution : type_of% @OMA.S_mo_138451.main := by
  intro R _ rev hr ht
  constructor
  · intro S
    simp only [hr]
    exact ⟨fun h => ⟨fun x hx y hy => h y hy x hx, fun x hx y hy => h y hy x hx⟩,
      fun h x hx y hy => h.2 y hy x hx⟩
  · intro x y
    rw [hr, hr, ← neg_sub (x * y) (y * x)]
    refine ⟨rfl, ?_, ?_⟩
    · intro h
      apply sub_eq_zero.mp
      apply ht
      exact (congrArg (fun z => z + (x * y - y * x)) h.symm).trans (neg_add_cancel _)
    · intro h
      simp [h]
