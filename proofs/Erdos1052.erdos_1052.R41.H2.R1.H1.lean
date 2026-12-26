import OMAReductions.R_Erdos1052_erdos_1052_R41_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R41_H2_R1.H1 := by
  intro t m s hm ht h
  rw [add_mul, one_mul] at h
  have he : 2 ∣ t * s := dvd_mul_of_dvd_left ht s
  obtain ⟨k, hk⟩ : 2 ∣ s := by omega
  rw [hk] at h
  have bal : k + t * k = t * m := by
    rw [mul_left_comm t 2 k] at h
    omega
  have lt : k < m := by
    by_contra! hmk
    have := Nat.mul_le_mul_left t hmk
    omega
  refine ⟨m - k, by omega, ?_, ?_⟩
  · rw [add_mul, one_mul, Nat.mul_sub]
    omega
  · rw [mul_assoc, Nat.mul_sub]
    omega
