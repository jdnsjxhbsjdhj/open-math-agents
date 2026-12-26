import OMAStatements.S_mo_514462

open OMA.S_mo_514462

theorem OMA.solution : type_of% @OMA.S_mo_514462.main := by
  have aux : ∀ (l : List Bool) (x : ℤ),
      walk x l = x - 2 * l.count true + 2 * l.count false ∧
      l.length = l.count true + l.count false := by
    intro l
    induction l with
    | nil => intro x; simp [walk]
    | cons b l ih =>
      intro x
      cases b
      · have h := ih (x + 2)
        simp [walk, List.count_cons]
        omega
      · have h := ih (x - 2)
        simp [walk, List.count_cons]
        omega
  intro x u v h
  have a := aux (u ++ v) x
  have b := aux u x
  refine ⟨(u ++ v).count true, rfl, ?_, ?_, ?_⟩
  all_goals simp only [List.count_append, abs_le] at *
  all_goals omega
