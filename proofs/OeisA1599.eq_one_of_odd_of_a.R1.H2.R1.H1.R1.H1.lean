import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1.H1 := by
  rintro e n hn ho hp _ ⟨m, rfl⟩
  have hm := (Nat.odd_mul.mp ho).1
  have hp' : ¬ IsPrimePow m := fun h ↦
    hp (by simpa [pow_two] using h.pow (k := 2) (by decide))
  by_cases h : 15 ≤ m
  · exact (e m h hm hp' (by simpa [pow_two] using hn.2)).elim
  · obtain ⟨k, rfl⟩ := hm
    have : k ≤ 6 := by omega
    interval_cases k <;> first
      | rfl
      | exact (hp' ((isPrimePow_nat_iff _).2 ⟨3, 2, by decide, by decide, rfl⟩)).elim
      | exact (hp' (Nat.Prime.isPrimePow (by norm_num))).elim
