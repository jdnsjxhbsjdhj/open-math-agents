import OMAReductions.R_Erdos1108_erdos_1108_parts_ii_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H3_R2.H1 := by
  intro m p hp hle hlt
  induction m, hle using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [Nat.factorial_succ, pow_two]
    intro hd
    exact Nat.not_succ_le_self k (hp.dvd_factorial.mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd))
  | succ n hn ih =>
    have hnd : ¬ p ∣ n + 1 := by
      rintro ⟨k, hk⟩
      have hk2 : 2 ≤ k := by
        by_contra! h
        interval_cases k <;> simp_all <;> omega
      have := Nat.mul_le_mul_right p hk2
      rw [mul_comm k p] at this
      omega
    rw [Nat.factorial_succ]
    intro hd
    exact ih (by omega) (((hp.coprime_iff_not_dvd.mpr hnd).pow_left 2).dvd_of_dvd_mul_left hd)
