import OMAStatements.S_mo_25992
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_25992.main := by
  intro K A M _ _ _ _ _ D₁ D₂ L₁ L₂ hcomm hL₁ hL₂ a m
  simp only [hL₁, hL₂, map_add, hcomm, smul_add, smul_sub, add_smul, mul_smul, smul_smul]
  abel
