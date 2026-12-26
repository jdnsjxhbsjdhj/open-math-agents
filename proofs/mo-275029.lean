import OMAStatements.S_mo_275029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275029.main := by
  intro C D _ _ _ _ F _ _ _ X Y
  refine ⟨?_, ?_, ⟨F.map_injective, F.map_surjective⟩⟩
  · intro f
    constructor
    · intro h0
      exact F.map_injective (by rw [h0, F.map_zero X Y])
    · rintro rfl; exact F.map_zero X Y
  · intro f
    exact ⟨fun _ ↦ CategoryTheory.isIso_of_fully_faithful F f, fun _ ↦ inferInstance⟩
