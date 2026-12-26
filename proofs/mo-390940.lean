import OMAStatements.S_mo_390940

open OMA.S_mo_390940

theorem OMA.solution : type_of% @OMA.S_mo_390940.main := by
  intro K _ a q ha hq r
  rw [← Finset.prod_div_distrib, ← Finset.card_range r, ← Finset.prod_const]
  simp only [Finset.card_range]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.mul_comm 2 i, Nat.mul_comm 2 (i+1), pow_mul, pow_mul, pow_succ]
  have hi : q ^ i ≠ 0 := pow_ne_zero i hq
  have form (x : K) (hx : x ≠ 0) : x - x⁻¹ = -(1-x^2)/x := by
    field_simp
    ring
  rw [form _ (mul_ne_zero ha hi), form _ (mul_ne_zero hi hq),
    div_div_div_comm, neg_div_neg_eq, mul_pow, mul_pow]
  field_simp
