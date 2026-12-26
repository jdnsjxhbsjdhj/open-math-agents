import OMAStatements.S_mo_198305
import Mathlib

open OMA.S_mo_198305

theorem OMA.solution : type_of% @OMA.S_mo_198305.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n k; unfold vdimHyp; exact ⟨by ring, by omega⟩
  · intro n d; unfold vdimHyp; omega
  · intro n d h; unfold vdimHyp; exact ⟨by omega, by omega⟩
  · unfold vdimHyp; norm_num
  · exact ⟨by norm_num, by norm_num, fun N2 n2 n1 h => by linarith⟩
