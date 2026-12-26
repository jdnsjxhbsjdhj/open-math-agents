import OMAStatements.S_mo_310235

open OMA.S_mo_310235

theorem OMA.solution : type_of% @OMA.S_mo_310235.main := by
  constructor
  · intro p q hp hq hpq
    have bound : ∀ m n : ℕ, 1 ≤ m → q ^ m ≡ 1 [MOD p ^ n] → p ^ n ≤ q ^ m - 1 := by
      intro m n hm hc
      have hpow : 1 < q ^ m := by
        simpa using pow_lt_pow_right₀ hq.one_lt (show 0 < m by omega)
      have hd : p ^ n ∣ q ^ m - 1 :=
        (Nat.modEq_iff_dvd' hpow.le).mp hc.symm
      exact Nat.le_of_dvd (by omega) hd
    refine ⟨bound, ?_⟩
    intro M
    refine ⟨q ^ M, ?_⟩
    intro n hn
    haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hc : Nat.Coprime q p := by
      apply (hq.coprime_iff_not_dvd).2
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with he | he
      · exact hq.ne_one he
      · exact hpq he.symm
    have hu : IsUnit (q : ZMod (p ^ n)) :=
      (ZMod.isUnit_iff_coprime _ _).2 (hc.pow_right n)
    have ho : 0 < orderOf (q : ZMod (p ^ n)) := hu.isOfFinOrder.orderOf_pos
    have he : q ^ orderOf (q : ZMod (p ^ n)) ≡ 1 [MOD p ^ n] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using pow_orderOf_eq_one (q : ZMod (p ^ n))
    have hb := bound _ n ho he
    by_contra! h
    have hqpow := pow_lt_pow_right₀ hq.one_lt h
    have hppow : n < p ^ n := Nat.lt_pow_self hp.one_lt
    omega
  · intro q B h hq hp hb n
    letI : Fact q.Prime := ⟨hq⟩
    have hn : h n ≠ 0 := by have := hp n; omega
    refine ⟨pow_padicValNat_dvd, pow_le_pow_right₀ hq.one_lt.le (hb n), ?_⟩
    intro hd
    have hh := (padicValNat_dvd_iff_le hn).mp hd
    have := hb n
    omega
