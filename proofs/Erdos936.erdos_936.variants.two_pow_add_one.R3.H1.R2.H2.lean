import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R2

private theorem primitive936 (a b : ℕ) (hab : a.Coprime b) :
    (a ^ 2 + a * b + b ^ 2).Coprime (a * b * (a + b)) := by
  have ha : (a ^ 2 + a * b + b ^ 2).Coprime a := by
    have eqn : a ^ 2 + a * b + b ^ 2 = b ^ 2 + (a + b) * a := by ring
    rw [eqn, Nat.coprime_add_mul_right_left]
    exact (hab.symm.pow_left 2)
  have hb : (a ^ 2 + a * b + b ^ 2).Coprime b := by
    have eqn : a ^ 2 + a * b + b ^ 2 = a ^ 2 + (a + b) * b := by ring
    rw [eqn, Nat.coprime_add_mul_right_left]
    exact hab.pow_left 2
  have hc : (a ^ 2 + a * b + b ^ 2).Coprime (a + b) := by
    have eqn : a ^ 2 + a * b + b ^ 2 = a ^ 2 + b * (a + b) := by ring
    rw [eqn, Nat.coprime_add_mul_right_left]
    exact ((Nat.coprime_self_add_right.mpr hab).pow_left 2)
  exact (ha.mul_right hb).mul_right hc

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R2.H2 := by
  intro a b hab
  exact primitive936 a b hab
