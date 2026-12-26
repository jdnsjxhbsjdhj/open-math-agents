import OMAStatements.S_mo_361926

open OMA.S_mo_361926

theorem OMA.solution : type_of% @OMA.S_mo_361926.main := by
  intro X W _ _ i j p q hp hq hi hj
  have pi : p.comp i = ContinuousMap.id X := by ext x; exact hp x
  have qj : q.comp j = ContinuousMap.id X := by ext x; exact hq x
  have a : (j.comp (q.comp i)).Homotopic i :=
    hj.comp (ContinuousMap.Homotopic.refl i)
  have b : (i.comp (p.comp j)).Homotopic j :=
    hi.comp (ContinuousMap.Homotopic.refl j)
  refine ⟨?_, ?_, a⟩
  · rw [← pi]
    exact (ContinuousMap.Homotopic.refl p).comp a
  · rw [← qj]
    exact (ContinuousMap.Homotopic.refl q).comp b
