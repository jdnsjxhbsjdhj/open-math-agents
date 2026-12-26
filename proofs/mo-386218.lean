import OMAStatements.S_mo_386218

theorem OMA.solution : type_of% @OMA.S_mo_386218.main := by
  intro X R _ front back a b p q ha hb cup
  have vanish (n i : ℕ) (x : X) (h : i < p ∨ n-i < q) :
      a i (front n i x) * b (n-i) (back n i x) = 0 := by
    rcases h with h | h
    · rw [ha i h, zero_mul]
    · rw [hb _ h, mul_zero]
  constructor
  · intro n hn x
    exact Finset.sum_eq_zero fun i hi => vanish n i x (by have := Finset.mem_range.mp hi; omega)
  · intro x
    unfold cup
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (by omega))]
    · rw [Nat.add_sub_cancel_left]
    · intro i hm hi
      exact vanish (p+q) i x (by have := Finset.mem_range.mp hm; omega)
