import OMAStatements.S_mo_306067

open OMA.S_mo_306067

theorem OMA.solution : type_of% @OMA.S_mo_306067.main := by
  intro M X Y _ _ _ m u D _ F
  refine ⟨?_, ?_, ?_⟩
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    rfl
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl
