import OMAReductions.R_Erdos203_erdos_203_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos203_erdos_203_R2_H1_R1.H2 := by
  intro p D x hp _ hx
  letI : Fact p.Prime := ⟨hp⟩
  let G := (ZMod p)ˣ
  let m := (p - 1) / D.gcd (p - 1)
  have hc : Nat.card G = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hm : m ∣ p - 1 := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hm
    have := hp.two_le
    omega
  have he : (powMonoidHom D : G →* G).range = (powMonoidHom m : G →* G).ker := by
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨y, rfl⟩
      change (y ^ D) ^ m = 1
      rw [← pow_mul]
      apply orderOf_dvd_iff_pow_eq_one.mp
      apply (orderOf_dvd_natCard y).trans
      rw [hc, ← Nat.mul_div_cancel' (Nat.gcd_dvd_right D (p - 1))]
      exact mul_dvd_mul (Nat.gcd_dvd_left _ _) (dvd_refl m)
    · rw [IsCyclic.card_powMonoidHom_range, IsCyclic.card_powMonoidHom_ker, hc,
        Nat.gcd_eq_right hm, Nat.gcd_comm (p - 1) D]
  let y : G := (IsUnit.of_pow_eq_one hx hm0).unit
  have hy : y ∈ (powMonoidHom D : G →* G).range := by
    rw [he]
    change y ^ m = 1
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hx
  obtain ⟨z, hz⟩ := hy
  change z ^ D = y at hz
  have h : (-(x : ZMod p)) * (↑(z⁻¹) : ZMod p) ^ D = 1 := by
    change (↑y : ZMod p) * _ = 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, hz, mul_inv_cancel]
    rfl
  refine ⟨(↑(z⁻¹) : ZMod p).val, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [neg_mul] at h
  rw [← h, add_neg_cancel]
