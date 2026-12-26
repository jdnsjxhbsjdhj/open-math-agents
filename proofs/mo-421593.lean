import OMAStatements.S_mo_421593

theorem OMA.solution : type_of% @OMA.S_mo_421593.main := by
  intro G B _ _ _ n P Q hP hQ
  have hz (g : G) : n • (g • Q - Q) = 0 := by
    rw [smul_sub, ← smul_comm, hQ, hP, sub_self]
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro g h
    rw [mul_smul, smul_sub]
    abel
  · intro R hr
    refine ⟨by rw [smul_sub,hr,hQ,sub_self], ?_⟩
    intro g
    rw [smul_sub]
    abel
  · constructor
    · rintro ⟨T, ht, he⟩
      refine ⟨Q-T, ?_, by rw [smul_sub,hQ,ht,sub_zero]⟩
      intro g
      rw [smul_sub]
      calc
        _ = (g • Q - Q) + Q - g • T := by abel
        _ = _ := by rw [he g]; abel
    · rintro ⟨R,hR,hr⟩
      refine ⟨Q-R,by rw [smul_sub,hQ,hr,sub_self],?_⟩
      intro g
      rw [smul_sub,hR]
      abel
