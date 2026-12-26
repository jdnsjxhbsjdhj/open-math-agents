import OMAStatements.S_mo_316151

/-!
A prime `p` with `orderOf 2 = k` in `ℤ/p` divides `2 ^ k - 1`. The product of the distinct prime
factors of `2 ^ k - 1` is at least `2 ^ (their number)` and at most `2 ^ k - 1 < 2 ^ k`, so there
are fewer than `k` of them.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  have h := Nat.one_lt_two_pow hk.ne'
  refine (Set.ncard_le_ncard ?_ (Finset.finite_toSet (2 ^ k - 1).primeFactors)).trans ?_
  · rintro p ⟨hp, e⟩
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, by omega⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega)]
    simp [← e, pow_orderOf_eq_one]
  rw [Set.ncard_coe_finset, ← Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
  exact (Finset.pow_card_le_prod _ id _ fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le).trans
    ((Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd _)).trans (Nat.sub_le _ _))
