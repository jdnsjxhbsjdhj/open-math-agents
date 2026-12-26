import OMAStatements.S_mo_271623

open OMA.S_mo_271623

private theorem prime_exponents (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (k l : ℤ) (h : (p : ℚ) ^ k * (q : ℚ) ^ l = 1) :
    k = 0 ∧ l = 0 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hk : k = (k.toNat : ℤ) - ((-k).toNat : ℤ) := by omega
  have hl : l = (l.toNat : ℤ) - ((-l).toNat : ℤ) := by omega
  have he : p ^ k.toNat * q ^ l.toNat = p ^ (-k).toNat * q ^ (-l).toNat := by
    have hh := h
    rw [hk, hl] at hh
    rw [zpow_sub₀ hp0, zpow_sub₀ hq0] at hh
    simp only [zpow_natCast] at hh
    field_simp at hh
    exact_mod_cast hh
  have hpq' : ¬ p ∣ q := by
    intro hd
    exact hpq ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one)
  have hqp' : ¬ q ∣ p := by
    intro hd
    exact hpq.symm ((Nat.dvd_prime hp).mp hd |>.resolve_left hq.ne_one)
  have no_left (x y : ℕ) (hx : x.Prime) (hn : ¬ x ∣ y) (a b c : ℕ)
      (ha : 0 < a) (hh : x ^ a * y ^ b = y ^ c) : False := by
    have hd : x ∣ y ^ c := hh ▸ dvd_mul_of_dvd_left (dvd_pow_self x ha.ne') _
    exact hn (hx.dvd_of_dvd_pow hd)
  constructor
  · by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hz : k.toNat = 0 := by omega
      have ha : 0 < (-k).toNat := by omega
      exact no_left p q hp hpq' _ _ _ ha (by simpa [hz] using he.symm)
    · have hz : (-k).toNat = 0 := by omega
      have ha : 0 < k.toNat := by omega
      exact no_left p q hp hpq' _ _ _ ha (by simpa [hz] using he)
  · by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hz : l.toNat = 0 := by omega
      have ha : 0 < (-l).toNat := by omega
      exact no_left q p hq hqp' _ _ _ ha (by simpa [hz, mul_comm] using he.symm)
    · have hz : (-l).toNat = 0 := by omega
      have ha : 0 < l.toNat := by omega
      exact no_left q p hq hqp' _ _ _ ha (by simpa [hz, mul_comm] using he)

theorem OMA.solution : type_of% @OMA.S_mo_271623.main := by
  refine ⟨prime_exponents, ?_, ?_, ?_⟩
  · intro p q hp hq hpq
    rintro ⟨r, hr⟩
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
    have hlq := (Real.log_pos hq1).ne'
    rw [Rat.cast_def] at hr
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    have he : (r.den : ℝ) * Real.log p + -(r.num : ℝ) * Real.log q = 0 := by
      have hh := (div_eq_div_iff hd hlq).mp hr
      push_cast
      linarith
    have hz : (p : ℝ) ^ (r.den : ℤ) * (q : ℝ) ^ (-r.num) = 1 := by
      rw [← Real.exp_log (mul_pos (zpow_pos hp0 _) (zpow_pos hq0 _)),
        Real.log_mul (zpow_ne_zero _ hp0.ne') (zpow_ne_zero _ hq0.ne'),
        Real.log_zpow, Real.log_zpow]
      push_cast
      rw [he, Real.exp_zero]
    have hzq : (p : ℚ) ^ (r.den : ℤ) * (q : ℚ) ^ (-r.num) = 1 := by
      apply Rat.cast_injective (α := ℝ)
      simpa only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_natCast, Rat.cast_one] using hz
    exact r.den_nz (by exact_mod_cast (prime_exponents p q hp hq hpq _ _ hzq).1)
  · intro a b c ha hb hc k l
    rw [Real.log_div (mul_ne_zero (zpow_ne_zero _ ha.ne') (zpow_ne_zero _ hb.ne')) hc.ne',
      Real.log_mul (zpow_ne_zero _ ha.ne') (zpow_ne_zero _ hb.ne'),
      Real.log_zpow, Real.log_zpow]
  · intro p _ _ u v
    rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card _
