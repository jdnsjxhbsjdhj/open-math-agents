import OMAStatements.S_mo_459085

theorem OMA.solution : type_of% @OMA.S_mo_459085.main := by
  refine ⟨?_, ?_, ?_, ?_, by decide⟩
  · intros
    rw [abs_eq_max_neg]
    omega
  · intros
    omega
  · intro a b p h
    simp only [Int.even_iff]
    omega
  · intros
    omega
