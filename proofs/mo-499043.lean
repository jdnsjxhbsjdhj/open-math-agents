import OMAStatements.S_mo_499043

open OMA.S_mo_499043 (exponentialSum)

/--
The shift by `2πi/β` in coordinate `j` gives each summand an exponential
factor of one, and its distinct integer multiples translate the common zero at the origin.
-/
theorem OMA.solution : type_of% @OMA.S_mo_499043.main := by
  intro n m r a b index j β hβ hfreq hzero
  let period : ℂ := 2 * Real.pi * Complex.I / β
  let v : Fin n → ℂ := fun l => if l = j then period else 0
  have hvj : v j = period := if_pos rfl
  have hperiod : period ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero) hβ
  have hv : v ≠ 0 := by
    intro h
    exact hperiod (hvj.symm.trans (congrFun h j))
  have hshift (i : Fin m) (q : Fin r) :
      Complex.exp (b i q * v (index i q)) = 1 := by
    by_cases h : index i q = j
    · obtain ⟨k, hk⟩ := hfreq i q h
      rw [h, hvj, hk, mul_assoc]
      dsimp [period]
      rw [mul_div_cancel₀ _ hβ, Complex.exp_int_mul_two_pi_mul_I]
    · simp [v, h]
  have hper (i : Fin m) : Function.Periodic (exponentialSum a b index i) v := by
    intro z
    unfold exponentialSum
    apply Finset.sum_congr rfl
    intro q _
    rw [Pi.add_apply, mul_add, Complex.exp_add, hshift i q, mul_one]
  refine ⟨v, hv, hper, smul_left_injective ℤ hv, ?_⟩
  intro k i
  exact ((hper i).zsmul_eq k).trans (hzero i)
