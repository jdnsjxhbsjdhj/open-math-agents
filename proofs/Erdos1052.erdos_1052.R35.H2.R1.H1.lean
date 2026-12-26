import OMAReductions.R_Erdos1052_erdos_1052_R35_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R35_H2_R1.H1 := by
  intro p a e hp hd h8
  have hres : ∀ (x : ZMod 8) (n : ℕ), 1 + x ^ n = 0 → x = 7 := by
    intro x n
    induction n using Nat.twoStepInduction with
    | zero => rw [pow_zero]; decide +revert
    | one => rw [pow_one]; revert x; decide
    | more n ih _ =>
      rw [pow_add]
      exact fun h => ih ((by decide : ∀ u v : ZMod 8,
        1 + v * u ^ 2 = 0 → 1 + v = 0) x (x ^ n) h)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h8
  push_cast at hz
  have h7 : p % 8 = 7 := by
    have hv := congrArg ZMod.val (hres p e hz)
    rw [ZMod.val_natCast] at hv
    exact hv
  haveI : Fact p.Prime := ⟨hp⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (.inr h7)
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at he
  have hpow : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)
  have hsq := hs.pow a
  rw [hpow, ZMod.exists_sq_eq_neg_one_iff] at hsq
  omega
