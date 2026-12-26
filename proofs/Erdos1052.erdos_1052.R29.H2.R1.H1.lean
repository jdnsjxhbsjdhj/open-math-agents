import OMAReductions.R_Erdos1052_erdos_1052_R29_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R29_H2_R1.H1 := by
  intro a p e hp hd
  haveI : Fact p.Prime := ⟨hp⟩
  have h7 : p % 8 ≠ 7 := by
    intro h
    have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr h)
    have hz := (ZMod.natCast_eq_zero_iff (2^a + 1) p).mpr hd
    push_cast at hz
    have ht := hs.pow a
    rw [eq_neg_of_add_eq_zero_left hz] at ht
    exact (ZMod.exists_sq_eq_neg_one_iff.mp ht) (by omega)
  have hmod : (p : ZMod 8) ≠ 7 := by
    intro h
    apply h7
    rw [← ZMod.val_natCast, h]
    decide
  have hpow : ∀ x : ZMod 8, x ^ e = 1 ∨ x ^ e = x ∨ x ^ e = x^2 ∨ x ^ e = 0 := by
    intro x
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ]
      rcases ih with h | h | h | h
      · simp [h]
      · simp [h, pow_two]
      · rw [h]
        exact (by decide : ∀ y : ZMod 8, y^2*y = 1 ∨ y^2*y = y ∨ y^2*y = y^2 ∨ y^2*y = 0) x
      · simp [h]
  by_contra! hb
  have hd8 : 8 ∣ 1 + p^e :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) (by positivity)).mpr hb
  have hz := (ZMod.natCast_eq_zero_iff (1 + p^e) 8).mpr hd8
  push_cast at hz
  rcases hpow p with h | h | h | h <;> rw [h] at hz
  · exact (by decide : (1 : ZMod 8) + 1 ≠ 0) hz
  · exact hmod ((by decide : ∀ x : ZMod 8, 1 + x = 0 → x = 7) _ hz)
  · exact (by decide : ∀ x : ZMod 8, 1 + x^2 ≠ 0) _ hz
  · exact (by decide : (1 : ZMod 8) + 0 ≠ 0) hz
