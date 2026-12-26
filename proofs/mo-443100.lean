import OMAStatements.S_mo_443100

open OMA.S_mo_443100

theorem OMA.solution : type_of% @OMA.S_mo_443100.main := by
  intro G A _ _ _ n x y hy hx
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rw [smul_sub, ← smul_comm g n y, hy, hx, sub_self]
  · intro g h
    rw [mul_smul, smul_sub]
    abel
  · constructor
    · rintro ⟨t, ht, he⟩
      refine ⟨y - t, by rw [smul_sub, hy, ht, sub_zero], fun g => ?_⟩
      rw [smul_sub, sub_eq_iff_eq_add.mp (he g)]
      abel
    · rintro ⟨z, hz, he⟩
      refine ⟨y - z, by rw [smul_sub, hy, hz, sub_self], fun g => ?_⟩
      rw [smul_sub, he]
      abel
