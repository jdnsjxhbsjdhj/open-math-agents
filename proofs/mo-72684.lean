import OMAStatements.S_mo_72684

theorem OMA.solution : type_of% @OMA.S_mo_72684.main := by
  intro f g s hs hid
  constructor
  · rintro ⟨x, hx⟩
    have h1 := hid x
    have h2 := hs x
    simp [hx] at h1
    linarith
  · intro x
    have h1 := hid x
    have h2 := hs x
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (g x) (f x)
    nlinarith
