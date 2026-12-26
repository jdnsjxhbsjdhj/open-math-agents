import OMAStatements.S_mo_134741
import Mathlib

open OMA.S_mo_134741 in
theorem OMA.solution : type_of% @OMA.S_mo_134741.main := by
  unfold isNondegenLDS isDiscreteSeries isWeaklyDom minimalKType
  refine ⟨?_, ?_, ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_, ?_⟩
  · rintro ⟨a, b⟩ h
    dsimp only at *
    omega
  · rintro ⟨a, b⟩ h
    exact h.1
  · norm_num
  · norm_num
  · rintro ⟨a, b⟩ h
    refine ⟨?_, by norm_num⟩
    dsimp only at *
    omega
  · rintro ⟨a, b⟩
    dsimp only
    omega
