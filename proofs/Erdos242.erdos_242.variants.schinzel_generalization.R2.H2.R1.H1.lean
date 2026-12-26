import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H2_R1.H1 := by
  intro n x hn hx
  let m := n * x
  have h : 2 * x ≤ m := Nat.mul_le_mul_right x hn
  have hm : 1 < m := by omega
  refine ⟨m + 1, m * (m + 1), by omega, ?_, ?_⟩
  · simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hm (Nat.succ_pos m)
  · change (1 : ℚ) / (m : ℚ) = _
    have hp : 0 < m := by omega
    rw [Nat.cast_mul m (m + 1), Nat.cast_add, Nat.cast_one]
    field_simp
    <;> ring
