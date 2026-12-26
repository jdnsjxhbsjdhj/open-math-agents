import OMAStatements.S_mo_358489

open OMA.S_mo_358489

theorem OMA.solution : type_of% @OMA.S_mo_358489.main := by
  intro A B C _ _ _ f g P Q m n hm hn hf hg sep
  constructor
  · rintro ⟨d, hd, hx⟩
    apply sep
    · exact ⟨d, hd, by rw [smul_comm, hx, smul_zero]⟩
    · rw [map_nsmul]
      obtain ⟨k, hk⟩ := Nat.dvd_lcm_left m n
      rw [hk, mul_comm, mul_smul, hf, smul_zero]
    · rw [map_nsmul]
      obtain ⟨k, hk⟩ := Nat.dvd_lcm_right m n
      rw [hk, mul_comm, mul_smul, hg, smul_zero]
  · exact fun h => ⟨_, Nat.lcm_pos hm hn, h⟩
