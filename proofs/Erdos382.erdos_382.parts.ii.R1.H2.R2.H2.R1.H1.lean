import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1.H1 := by
  intro p m a b hp hm ha hb hab hdvd q hq hqm hm0
  obtain ⟨c, rfl⟩ := hdvd
  have hc0 : c ≠ 0 := by rintro rfl; simp at hm0
  have ha0 : a ≠ 0 := by rintro rfl; simp at hab; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; omega
  have hc : c ≤ p := by
    by_contra h
    have h' : p + 1 ≤ c := by omega
    have := Nat.mul_le_mul hab h'
    nlinarith
  rcases (Nat.Prime.dvd_mul hq).mp hqm with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) h).trans ha
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) h).trans hb
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) h).trans hc
