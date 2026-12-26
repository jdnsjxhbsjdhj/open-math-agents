import OMAStatements.S_mo_383526
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383526.main := by
  intro A B C r s u v w hr hs b c hb hc h
  choose a ha hu using h
  refine ⟨a, fun n => ⟨hu n _ ⟨?_, ?_⟩, ha n⟩, fun a' h' => funext fun n => hu n _ (h' n).2⟩
  · rw [hr, (ha (n+1)).1, hb]
  · rw [hs, (ha (n+1)).2, hc]
