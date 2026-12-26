import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R1.H1 := by
  intro k p hp hd
  have hf : p ∣ Nat.fermatNumber k :=
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.odd_fermatNumber k).not_two_dvd_nat hf
  obtain ⟨m, hm⟩ := Nat.pow_pow_add_primeFactors_one_lt (a := 2) (n := k) hp hp2 hf
  have hneg : (2 : ZMod (p ^ 2)) ^ (2 ^ k) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    unfold Nat.fermatNumber at hd
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : p - 1 = 2 ^ (k + 1) * m := by rw [hm, Nat.add_sub_cancel, mul_comm]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by positivity : 0 < 2 ^ (p - 1)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, he, pow_mul, pow_succ 2 k,
    pow_mul, hneg, neg_one_sq, one_pow, sub_self]
