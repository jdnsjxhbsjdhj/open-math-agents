import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R2_H3_R2.H1 := by
  intro n p j hp hj hdig
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hdig
  rw [pow_succ, Nat.mod_mul]
  nlinarith [Nat.mul_le_mul_left (p ^ i) hdig, Nat.zero_le (n % p ^ i)]
