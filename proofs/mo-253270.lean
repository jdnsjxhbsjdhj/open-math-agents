import OMAStatements.S_mo_253270

open CategoryTheory OMA.S_mo_253270

theorem OMA.solution : type_of% @OMA.S_mo_253270.main := by
  intro B _ q hq
  have const (X : Type) [TopologicalSpace X] [PreconnectedSpace X]
      (f : X → B) (hf : Continuous f) (x y : X) : q (f x) = q (f y) := by
    exact ((IsLocallyConstant.iff_continuous _).mpr (hq.comp hf)).apply_eq_of_preconnectedSpace x y
  refine ⟨const, ?_⟩
  rintro ⟨f, hf, he⟩
  have h := const ℝ f hf 0 1
  simp [he] at h
