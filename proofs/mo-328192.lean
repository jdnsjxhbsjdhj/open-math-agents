import OMAStatements.S_mo_328192
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_328192.main := by
  intro X _ _
  have h : ∀ S : Set X, IsCompact S := fun S => TopologicalSpace.NoetherianSpace.isCompact S
  exact ⟨⟨h Set.univ⟩, h, fun U V _ _ _ _ => h _⟩
