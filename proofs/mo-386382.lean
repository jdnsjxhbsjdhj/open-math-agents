import OMAStatements.S_mo_386382

open OMA.S_mo_386382

theorem OMA.solution : type_of% @OMA.S_mo_386382.main := by
  intro K _ a b x y hb
  constructor
  · rintro ⟨hx, h⟩
    have e : y = y / x * x := (div_mul_cancel₀ y hx).symm
    have k : x * ((y / x) ^ 2 - a) = b := by
      apply mul_right_cancel₀ hx
      calc
        _ = (y / x * x) ^ 2 - a * x ^ 2 := by ring
        _ = b * x := by rw [← e, h]; ring
    have hn : (y / x) ^ 2 ≠ a := by
      intro he
      rw [he, sub_self, mul_zero] at k
      exact hb k.symm
    refine ⟨y / x, ⟨hn, (eq_div_iff (sub_ne_zero.mpr hn)).mpr k, e⟩, ?_⟩
    exact fun t ht => (eq_div_iff hx).mpr ht.2.2.symm
  · rintro ⟨t, ⟨ht, hx, hy⟩, _⟩
    have hn := sub_ne_zero.mpr ht
    have k := (eq_div_iff hn).mp hx
    refine ⟨hx.symm ▸ div_ne_zero hb hn, ?_⟩
    rw [hy]
    linear_combination x * k
