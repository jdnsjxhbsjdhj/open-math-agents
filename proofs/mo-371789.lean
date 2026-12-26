import OMAStatements.S_mo_371789

theorem OMA.solution : type_of% @OMA.S_mo_371789.main := by
  have hcoeff : ∀ (n k : ℕ),
      ((1 + (Polynomial.X : Polynomial ℤ)) ^ (n + 1)).coeff k = ((n + 1).choose k : ℤ) := by
    intro n k
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
  refine ⟨?_, ?_, hcoeff, ?_⟩
  · intro n p hp hpn
    refine ⟨?_, Nat.choose_pos (by omega)⟩
    have hn : n = (n - 1) + 1 := by omega
    have hpe : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hn, hpe]
    rw [mul_comm, ← Nat.add_one_mul_choose_eq, ← hn, mul_comm]
  · intro n _
    simp [Nat.choose_one_right, Nat.choose_self]
  · intro n _
    rw [hcoeff, hcoeff, Nat.choose_one_right, Nat.choose_succ_self_right]
    push_cast
    exact ⟨rfl, rfl⟩
