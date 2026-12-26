import OMAStatements.S_mo_390552

open OMA.S_mo_390552

theorem OMA.solution : type_of% @OMA.S_mo_390552.main := by
  intro V S P Q oracle correct v l tree
  induction tree with
  | empty v h => simp [h]
  | step v w s down inc lift rest ih =>
    rw [List.any_cons, Bool.or_eq_true, correct, ih]
    constructor
    · exact fun h => h.elim down inc
    · intro p
      by_cases hw : P w
      · exact Or.inr hw
      · exact Or.inl (lift p hw)
