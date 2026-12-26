import OMAStatements.S_mo_314291

open OMA.S_mo_314291

theorem OMA.solution : type_of% @OMA.S_mo_314291.main := by
  intro R _ d _ deriv
  have one : d 1 = 0 := by
    have h := deriv 1 1
    simp at h
    exact h
  constructor
  · intro x y
    ext <;> simp [OMA.S_mo_314291.sq, cup, deriv] <;> ring
  · intro a b ha
    simp [OMA.S_mo_314291.sq, cup, one, ha]
    ring
