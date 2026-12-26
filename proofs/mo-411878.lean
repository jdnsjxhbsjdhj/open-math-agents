import OMAStatements.S_mo_411878

theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab hA0 hB0 hA hB n
  have : ((A n).1 + (A n).2 + (B n).1 + (B n).2) % 2 = 1 := by
    induction n with
    | zero => simp [*]
    | succ k ih =>
      rcases hA k with h | h | h | h <;> rcases hB k with g | g | g | g <;>
        simp only [h, g] <;> omega
  intro h
  rw [h] at this
  omega
