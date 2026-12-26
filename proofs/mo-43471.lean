import OMAStatements.S_mo_43471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_43471.main := by
  intro C D _ _ F _ _ X Y f
  refine ⟨fun h ↦ CategoryTheory.isIso_of_fully_faithful F f, ?_, ?_⟩
  · intro h
    exact F.mono_of_mono_map h
  · intro h
    exact F.epi_of_epi_map h
