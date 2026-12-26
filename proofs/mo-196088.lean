import OMAStatements.S_mo_196088
import Mathlib

open OMA.S_mo_196088 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196088.main) := by
  intro h
  exact h (W := Unit) ⟨fun _ => True, fun _ => True, fun _ => True⟩ () trivial trivial trivial
