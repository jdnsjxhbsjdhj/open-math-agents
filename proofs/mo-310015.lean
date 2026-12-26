import OMAStatements.S_mo_310015

open OMA.S_mo_310015

theorem OMA.solution : type_of% @OMA.S_mo_310015.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R inst bd M D2 S1 h hM hD
    rw [h, hM, hD, zero_mul, zero_add]
  · intro w1 w2
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    have hmul : 2 * w1 = 0 := by rw [htwo, zero_mul]
    have hadd : w1 + w1 = 0 := (two_mul w1).symm.trans hmul
    refine ⟨hadd, ⟨?_, ?_⟩, hmul⟩
    · intro h
      exact (add_left_cancel (h.trans hadd.symm)).symm
    · rintro rfl
      exact hadd
  · intro σCP2 σS4 hCP hS k hk
    simpa [hCP, hS] using hk
  · dsimp
    norm_num [add_mul, mul_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Polynomial.coeff_X]
