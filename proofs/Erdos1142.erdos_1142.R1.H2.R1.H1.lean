import OMAReductions.R_Erdos1142_erdos_1142_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1142_erdos_1142_R1_H2_R1.H1 := by
  intro p hp k hk
  haveI : Fact p.Prime := ⟨hp⟩
  have h₂ := hp.two_le
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hkp : k < p
    · exact ⟨k, hk, hkp, le_rfl, Nat.ModEq.refl _⟩
    obtain ⟨j, hj, hjp, hjk, heq⟩ := ih (k - p + 1) (by omega) (by omega)
    refine ⟨j, hj, hjp, by omega, heq.trans ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow,
      pow_succ, show k = k - p + p from by omega, Nat.add_sub_cancel, pow_add,
      ZMod.pow_card]
