import OMAReductions.R_oeis_a372891_R1_H1_R1_H2_R1

/-!
Proof of `oeis-a372891.R1.H1.R1.H2.R1.H1`:
There is no prime `p` with `97 ≤ p ≤ 300`, `p % 24 = 13`, and
`p % 17 ∈ {9, 13, 15, 16}`. The only integer satisfying the congruence and
bound conditions is `p = 253 = 11 * 23`, which is composite.
-/

theorem OMA.solution : OMA.R_oeis_a372891_R1_H1_R1_H2_R1.H1 := by
  intro p hle hp hge h24 h17 _ _ _
  have hp253 : p = 253 := by omega
  subst hp253
  exact absurd hp (by norm_num)
