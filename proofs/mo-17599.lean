import OMAStatements.S_mo_17599

theorem OMA.solution : type_of% @OMA.S_mo_17599.main := by
  refine ⟨fun p d n hp => ?_, fun p _ R _ _ X n => by simp [add_pow_char_pow], fun p hp y n => by simpa using dvd_sub_pow_of_dvd_sub (a := 1 + (p : ℤ) * y) (b := 1) (by simp) n, fun S χ s hS hχ hs => Finset.prod_ne_zero_iff.2 fun p hp h => ?_⟩
  · have c m : Nat.card (Fin d → ZMod (p ^ m)) = p ^ (d * m) := by
      rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, mul_comm]
    let r := ZMod.castHom (pow_dvd_pow p (n.le_add_right 1)) (ZMod (p ^ n))
    let π := r.toAddMonoidHom.compLeft (Fin d)
    have hs : Function.Surjective π := (ZMod.ringHom_surjective r).comp_left
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hs).toEquiv, c, c, mul_add_one, pow_add] at h
    exact ⟨c n, π, hs, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h.symm⟩
  · have := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    nlinarith [hχ p hp, Real.rpow_nonneg (Nat.cast_nonneg p) (-s), Real.rpow_lt_one_of_one_lt_of_neg (x := p) (by exact_mod_cast (hS p hp).one_lt) (neg_lt_zero.2 hs)]
