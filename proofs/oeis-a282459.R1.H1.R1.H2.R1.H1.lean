import OMAReductions.R_oeis_a282459_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a282459_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
  exfalso
  rcases Nat.lt_or_ge k 1572 with h | h
  · have hu := Nat.mul_le_mul_left 43730115 (Nat.le_of_lt_succ h)
    rw [← hk] at hu
    have hl := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_of_lt hlo)) 1
    exact (by decide +kernel : ¬ 2 * 34359738386 + 1 ≤ 43730115 * 1571) (hl.trans hu)
  · have hl := Nat.mul_le_mul_left 43730115 h
    rw [← hk] at hl
    have hu := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hhi) 1
    exact (by decide +kernel : ¬ 43730115 * 1572 ≤ 2 * 34359739386 + 1) (hl.trans hu)
