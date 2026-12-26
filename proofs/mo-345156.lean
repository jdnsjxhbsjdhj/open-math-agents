import OMAStatements.S_mo_345156

open OMA.S_mo_345156

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  dsimp [f]
  have k (x y : ℝ) : x^2 + y^2 = 0 ↔ x = 0 ∧ y = 0 := by
    simp [add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)]
  have h (x : ℝ) : deriv (fun t : ℝ => (t^2)^2) x = 4*x^3 := by
    convert ((hasDerivAt_pow 2 x).fun_pow 2).deriv using 1 <;> norm_num <;> ring
  have hh := ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4).deriv
  exact ⟨by delta f; fun_prop, fun x y => ⟨by
    convert ((hasDerivAt_pow 2 x).add_const (y^2)).fun_pow 2 using 1 <;> norm_num [pow_succ] <;> (try ext) <;> ring, by
    convert ((hasDerivAt_pow 2 y).const_add (x^2)).fun_pow 2 using 1 <;> norm_num [pow_succ] <;> (try ext) <;> ring⟩,
    fun x y => ⟨by positivity, by simp [k], pow_le_one₀ (by positivity), fun h => by simp [h]⟩,
    fun x y => by simp [k]; try tauto, by simpa [h] using hh, by simpa [h] using hh⟩
