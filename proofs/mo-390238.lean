import OMAStatements.S_mo_390238

open OMA.S_mo_390238

theorem OMA.solution : type_of% @OMA.S_mo_390238.main := by
  intro G _ F f
  constructor
  · intro h x z
    rw [mul_assoc, h]
    simp
  · intro h x y
    simpa [mul_assoc] using h x (y * F x)
