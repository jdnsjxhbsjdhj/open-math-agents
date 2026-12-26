import OMAStatements.S_mo_392449
import Mathlib

open OMA.S_mo_392449

theorem OMA.solution : type_of% @OMA.S_mo_392449.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d
    refine ⟨by unfold blowupCube; ring, by ring, fun H E => by ring, by ring, fun g hg => by omega⟩
  · intro d ρY
    exact ⟨by omega, by ring⟩
  · intro u v w
    unfold tripleP1Cube
    exact ⟨by ring, by ring, by ring⟩
  · refine ⟨⟨by norm_num, by norm_num, by unfold blowupCube; ring, by norm_num⟩,
      ⟨by simp [tripleP1Cube], by norm_num, by unfold blowupCube; ring, by norm_num⟩,
      by norm_num, by norm_num, by norm_num⟩
  · intro r d
    exact ⟨by ring, by norm_num, by norm_num⟩
