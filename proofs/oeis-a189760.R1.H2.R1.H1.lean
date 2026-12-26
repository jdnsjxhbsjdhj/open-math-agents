import OMAReductions.R_oeis_a189760_R1_H2_R1

/-!
Prove `OMA.R_oeis_a189760_R1_H2_R1.H1` vacuously:
`r ≤ 300` contradicts `2^200 ≤ r`.
-/

theorem OMA.solution : OMA.R_oeis_a189760_R1_H2_R1.H1 := by
  intro r hle hge _
  have hlt : 300 < 2 ^ 200 :=
    lt_of_lt_of_le (by norm_num : 300 < 2 ^ 9)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  omega
