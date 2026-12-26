import OMAStatements.S_mo_389423
lemma c (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) : Nat.Coprime (p ^ n - 1) p := by
  refine Nat.coprime_of_dvd' fun k _ hk hkp => ?_
  have := Nat.dvd_sub (dvd_pow hkp (by omega : n ≠ 0)) hk
  rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ (by omega))] at this
theorem OMA.solution : type_of% @OMA.S_mo_389423.main := by
  refine ⟨c, fun p hp => ?_, fun _ _ _ => .mul, fun p n hp hn => ?_⟩
  · have hc := c p 2 hp (by simp)
    have h4 : 4 ≤ p ^ 2 := by nlinarith
    exact ⟨by omega, hc, fun d hd => ⟨hc.coprime_dvd_left hd, fun h => by
      have := hc.symm.eq_one_of_dvd (h.trans hd)
      omega⟩, mul_one_div_cancel (Nat.cast_ne_zero.2 (by omega))⟩
  · have k : (p : ZMod (p ^ n - 1)) * p ^ (n - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
      have := ZMod.natCast_self (p ^ n - 1)
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), sub_eq_zero] at this
      simpa using this
    exact ⟨.of_mul_eq_one _ k, k⟩
