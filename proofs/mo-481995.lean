import OMAStatements.S_mo_481995

open CategoryTheory OMA.S_mo_481995

theorem OMA.solution : type_of% @OMA.S_mo_481995.main := by
  intro R _ _ v p t m hv hp hm he
  have ht : t ≠ 0 := by
    intro h
    apply hp
    rw [← he, h, zero_pow (by omega : m ≠ 0)]
  have h1 := hv 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1
  have powv (n : ℕ) : v (t^n) = (n : ℤ) * v t := by
    induction n with
    | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; omega
    | succ n ih =>
      rw [pow_succ, hv _ _ (pow_ne_zero n ht) ht, ih, Nat.cast_succ]
      ring
  have heq := powv m
  rw [he] at heq
  refine ⟨⟨v t, heq⟩, ?_⟩
  intro h
  have hm' : (1 : ℤ) < m := by exact_mod_cast hm
  by_cases ht' : v t ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos (by omega : (0 : ℤ) ≤ m) ht'
    omega
  · have := mul_le_mul_of_nonneg_left (by omega : 1 ≤ v t) (by omega : (0 : ℤ) ≤ m)
    omega
