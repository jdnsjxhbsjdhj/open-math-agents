import OMAStatements.S_mo_391304

open OMA.S_mo_391304

theorem OMA.solution : type_of% @OMA.S_mo_391304.main := by
  intro σ natural
  funext n
  apply Equiv.ext
  intro x
  have test := natural 1 n (fun _ => x) 0
  exact test
