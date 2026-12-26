import OMAStatements.S_mo_373991

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_373991.main := by
  refine ⟨?_, ?_, fun K _ k => by cases k <;> simp <;> ring, ?_⟩
  · intro K _ a r c ha hr hlo hhi n
    induction n using Nat.strong_induction_on with | _ n ih
    refine (mul_eq_zero.1 ?_).resolve_left ha
    by_cases hn : n < r - 1
    · exact hlo n hn
    · simpa [ih (n + 1 - r) (by omega)] using hhi n (by omega)
  · refine ⟨by simp, fun n => by simp [pow_succ, Nat.factorial_succ]; ring, fun R hR => ?_⟩
    obtain ⟨n, h⟩ := ((FloorSemiring.tendsto_pow_div_factorial_atTop R).eventually_lt_const one_pos).exists
    exact ⟨n, by simpa [abs_mul] using (div_lt_one (by positivity)).1 h⟩
  · intro K _ r k hr hk
    have : k ≠ 0 := by rintro rfl; simp at hk
    rw [derivative_X_pow, natDegree_mul (by simp) (mul_ne_zero (C_ne_zero.2 hk) (by simp)), natDegree_X_pow, natDegree_C_mul_X_pow _ _ hk]
    omega
