import OMAStatements.S_mo_158498

open OMA.S_mo_158498

theorem OMA.solution : type_of% @OMA.S_mo_158498.main := by
  intro K _ _ Dx Dl x l y hxx hxl hlx hll hy0 hxl0 hl0 hl1 hy
  have hD2 : ∀ D : Derivation ℤ K K, D 2 = 0 := fun D => by simpa using D.map_natCast 2
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have dly : Dl y = -(x * (x - 1)) / (2 * y) := by
    have h := congrArg Dl hy
    simp only [Derivation.leibniz_pow, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero,
      hlx, hll, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    rw [eq_div_iff (mul_ne_zero h2 hy0)]
    linear_combination h
  have dxy : Dx y = (3 * x ^ 2 - 2 * (1 + l) * x + l) / (2 * y) := by
    have h := congrArg Dx hy
    simp only [Derivation.leibniz_pow, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero,
      hxx, hxl, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one] at h
    rw [eq_div_iff (mul_ne_zero h2 hy0)]
    linear_combination h
  have dlinv : Dl y⁻¹ = 1 / (2 * (x - l) * y) := by
    rw [Derivation.leibniz_inv, dly, smul_eq_mul]
    field_simp
    linear_combination (-1 : K) * hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [dlinv, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, hxx, hxl, hlx, hll, hD2 Dx, hD2 Dl, dly, dxy, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    linear_combination 4 * (-l ^ 3 + l ^ 2 * x + l ^ 2 - l * x + 4 * y ^ 2) * hy
  · simp only [dlinv, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, hxx, hxl, hlx, hll, dxy, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    linear_combination (-2 * l * (l - 1)) * hy
  · simp only [dlinv, Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, hxx, hxl, hlx, hll, dxy, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    linear_combination (-2 * (l - 1)) * hy
