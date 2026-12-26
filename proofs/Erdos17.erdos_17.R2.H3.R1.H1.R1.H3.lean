import OMAReductions.R_Erdos17_erdos_17_R2_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos17_erdos_17_R2_H3_R1_H1_R1.H3 := by
  refine ⟨24, ?_⟩
  intro m hm
  -- Absorb the factor four into the base before raising to the m-th power.
  have h : 4 * m ^ 4 < 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hstep : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by
        have hlin : 6 * (n + 1) ≤ 7 * n := by omega
        have hp := Nat.pow_le_pow_left hlin 4
        rw [mul_pow, mul_pow] at hp
        norm_num at hp
        omega
      rw [pow_succ 2]
      omega
  calc
    4 * (m ^ 4) ^ m ≤ 4 ^ m * (m ^ 4) ^ m :=
      Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (n := 4) (by decide) (show 1 ≤ m by omega))
    _ = (4 * m ^ 4) ^ m := (mul_pow _ _ _).symm
    _ < (2 ^ m) ^ m := Nat.pow_lt_pow_left h (by omega)
    _ = 2 ^ (m ^ 2) := by rw [← pow_mul, sq]
