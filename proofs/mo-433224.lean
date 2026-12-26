import OMAStatements.S_mo_433224

open OMA.S_mo_433224

theorem OMA.solution : type_of% @OMA.S_mo_433224.main := by
  intro G _ sign r hr f
  have two : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a*b = 1 := by
    decide
  constructor
  · intro h
    constructor
    · rw [← map_mul]
      exact h _ ((map_mul sign r r).trans (two _ _ hr hr))
    · intro x
      split
      · exact h x ‹_›
      · rename_i hx
        apply mul_right_cancel (b := f r)
        rw [← map_mul, ← map_mul, h (x*r) ((map_mul sign x r).trans (two _ _ hx hr)),
          h (r*r) ((map_mul sign r r).trans (two _ _ hr hr))]
  · rintro ⟨_, hf⟩ x hx
    rw [hf x, if_pos hx]
