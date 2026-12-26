import OMAStatements.S_mo_118450

open OMA.S_mo_118450

theorem OMA.solution : type_of% @OMA.S_mo_118450.main := by
  classical
  let p : Sphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨p, by simp [prescribed, Real.pi_pos], fun _ h => if_neg h, fun ⟨D, hp, h⟩ => ?_⟩
  simp [AngleData.deficit, hp, prescribed] at h
  linarith [Real.pi_pos, Finset.sum_nonneg (s := .univ) fun i _ =>
    (ite_nonneg (D.positive i).le le_rfl : 0 ≤ if D.vertex i = p then D.angle i else 0)]
