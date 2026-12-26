import OMAStatements.S_mo_131169

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_131169.main := by
  intro C _ _ _ _ _ _ _ t n hn e X _ _
  have : t.IsLE ((shiftFunctor C n).obj X) (-n) := t.isLE_shift X 0 n (-n) (by omega)
  have : t.IsLE X (-n) := t.isLE_of_iso (e.app X) (-n)
  exact t.isZero X (-n) 0 (by omega)
