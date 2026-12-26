import OMAStatements.S_mo_323600
import Mathlib

open OMA.S_mo_323600 in
theorem OMA.solution : type_of% @OMA.S_mo_323600.main := by
  intro M N k l n
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals try simp only [passesNoether, chi4, sig4, connSum4, CP2, CP2bar, blowupSum, Nat.odd_iff]
  all_goals try push_cast
  all_goals first | omega | ring | norm_num
