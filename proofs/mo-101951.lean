import OMAStatements.S_mo_101951
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_101951.main := by
  refine ⟨fun E2 KE ↦ ⟨by omega, fun ⟨k, hk⟩ ↦ ?_⟩, fun S ↦ ?_, by decide⟩
  · have hdiv : (E2 + KE) / 2 = k := by omega
    rw [hdiv, hk]; omega
  · exact ⟨fun h p hp heq ↦ h p hp (by omega), fun h p hp heq ↦ h p hp (by omega)⟩
