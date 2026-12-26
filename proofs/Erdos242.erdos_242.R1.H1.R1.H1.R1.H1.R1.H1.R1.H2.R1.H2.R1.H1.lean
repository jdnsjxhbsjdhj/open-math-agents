import OMAReductions.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hle hp _ h840
  exfalso
  have hmod : p % 840 = p := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at h840
  rcases h840 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hp.ne_one rfl
  · have h := hp.eq_one_or_self_of_dvd 11 ⟨11, rfl⟩; omega
  · have h := hp.eq_one_or_self_of_dvd 13 ⟨13, rfl⟩; omega
  · have h := hp.eq_one_or_self_of_dvd 17 ⟨17, rfl⟩; omega
  · omega
  · omega
