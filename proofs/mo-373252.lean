import OMAStatements.S_mo_373252
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373252.main := by
  refine ⟨fun e₁ e₂ χ₁ χ₂ g ↦ ⟨by ring, by ring⟩, by decide, by decide, ?_⟩
  intro e
  dsimp only
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
