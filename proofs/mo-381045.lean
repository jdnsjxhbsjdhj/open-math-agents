import OMAStatements.S_mo_381045

/- Frobenius obstruction in the additive group of extension classes. If a positive iterate of a class is equal to the original nonzero class, no iterate splits. This applies to periodic classes under pullback when zero detects splitting. No bundle or curve realizing such a class is constructed. -/
theorem OMA.solution : type_of% @OMA.S_mo_381045.main := by
  intro E _ F x d hd hx h n hn
  have periodic : ∀ k : ℕ, F^[d * k] x = x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  have hz : ∀ k : ℕ, F^[k] 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]
  have he := periodic n
  have le : n ≤ d * n := Nat.le_mul_of_pos_left n hd
  rw [← Nat.sub_add_cancel le, Function.iterate_add_apply, hn, hz] at he
  exact hx he.symm
