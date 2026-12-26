import OMAStatements.S_mo_242406
import Mathlib

open OMA.S_mo_242406

theorem OMA.solution : type_of% @OMA.S_mo_242406.main := by
  refine ⟨?_, ?_, by decide, by decide, fun p => by ring⟩
  · intro g; unfold weierCount; exact ⟨by push_cast; ring, rfl⟩
  · intro m; unfold paAbSurf; exact ⟨by ring, by norm_num, by norm_num⟩
