import OMAStatements.S_mo_156572
import Mathlib

open OMA.S_mo_156572

theorem OMA.solution : type_of% @OMA.S_mo_156572.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e1 e2 e3 f1 f2 f3
    unfold td1 td2 td3
    exact ⟨by ring, by ring, by ring⟩
  · unfold td1 td2 td3; norm_num
  · unfold ahat2 l2; norm_num
  · intro c1; unfold td1; constructor <;> intro h <;> linarith
