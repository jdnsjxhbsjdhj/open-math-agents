import OMAStatements.S_mo_392328

/- Numerical obstruction to descending a contraction. For a crepant linear projection with a nonzero effective exceptional class, every pulled back supporting form vanishing on a negative ray also kills a class outside that ray. No geometric contraction is constructed. -/
theorem OMA.solution : type_of% @OMA.S_mo_392328.main := by
  intro V W _ _ _ _ π K H C r e he hn hp hk hh
  refine ⟨e, he, by rw [hp, map_zero, hh], ?_⟩
  rintro ⟨a, _, ha⟩
  have h : a * K (π r) = 0 := by
    rw [ha, map_smul] at hp
    simpa using congrArg K hp
  have hz := (mul_eq_zero.mp h).resolve_right (ne_of_lt hk)
  exact hn (by rw [ha, hz, zero_smul])
