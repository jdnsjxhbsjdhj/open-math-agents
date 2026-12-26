import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R1_H1_R1.H1 := by
  intro m hp
  letI : Fact (4 * m + 1).Prime := ⟨hp⟩
  have h := ZMod.wilsons_lemma (4 * m + 1)
  rw [← Nat.factorial_mul_descFactorial (show 2 * m ≤ 4 * m + 1 - 1 by omega),
      Nat.cast_mul, ZMod.cast_descFactorial (show 2 * m ≤ 4 * m + 1 by omega),
      show 4 * m + 1 - 1 - 2 * m = 2 * m by omega,
      pow_mul, neg_one_sq, one_pow, one_mul, ← sq] at h
  exact h
