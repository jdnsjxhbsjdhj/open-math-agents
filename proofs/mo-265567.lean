import OMAStatements.S_mo_265567

open OMA.S_mo_265567

private theorem mukai_sign_sq (g : ℕ) :
    (-1 : ℤ) ^ g * (-1 : ℤ) ^ g = 1 := by
  rw [← mul_pow]
  norm_num

private theorem mukai_twice (g : ℕ) (p : ℤ × ℤ) :
    mukaiMat g (mukaiMat g p) = ((-1 : ℤ) ^ g * p.1, (-1 : ℤ) ^ g * p.2) :=
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_265567.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g n
    have h : (g.factorial : ℚ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero g
    exact ⟨mul_div_cancel_right₀ _ h, one_pow _, by norm_num, by norm_num,
      by norm_num, mukai_sign_sq g⟩
  · intro g p
    refine ⟨mukai_twice g p, ?_⟩
    rw [mukai_twice, mukai_twice]
    simp [← mul_assoc, mukai_sign_sq]
  · intro g p q
    unfold mukaiMat
    ring
  · intro g n hn hg
    dsimp [mukaiMat]
    refine ⟨?_, ?_, ?_⟩
    · simp [← mul_assoc, mukai_sign_sq]
    · rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
        mul_comm 2 g, pow_mul, pow_two]
    · intro m hm
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_pow]
  · intro g hg
    have h : (g - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
    have hq : ((g - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast h
    apply (div_eq_iff hq).2
    exact_mod_cast (show g.factorial = g * (g - 1).factorial by
      cases g with
      | zero => omega
      | succ k => simp [Nat.factorial_succ])
