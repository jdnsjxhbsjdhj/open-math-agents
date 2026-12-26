import OMAStatements.S_mo_456895

-- Sum of the quadratic character of x^3+ax vanishes (odd function, chi(-1) = -1 as p = 3 mod 4),
-- and each x contributes 1 + chi(x^3+ax) points.
theorem OMA.solution : type_of% @OMA.S_mo_456895.main := by
  intro p hp k hk a ha
  have := Fact.mk hp
  have h4 : p % 4 = 3 ∧ 2 ^ k = p + 1 := by
    have := hp.two_le; rcases k with _ | _ | m <;> simp [pow_succ] at hk ⊢ <;> omega
  have hS := Equiv.sum_comp (.neg _) fun x : ZMod p => quadraticChar (ZMod p) (x ^ 3 + a * x)
  have h2 (x : ZMod p) : quadraticChar (ZMod p) ((-x) ^ 3 + a * -x) = -quadraticChar (ZMod p) (x ^ 3 + a * x) := by
    rw [show (-x) ^ 3 + a * -x = -1 * (x ^ 3 + a * x) by ring, map_mul, quadraticChar_neg_one_iff_not_isSquare.2 (by rw [ZMod.exists_sq_eq_neg_one_iff]; omega)]; ring
  simp only [Equiv.neg_apply, h2, Finset.sum_neg_distrib] at hS
  have hcard : (Fintype.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + a * q.1} : ℤ) = ∑ x : ZMod p, (quadraticChar (ZMod p) (x ^ 3 + a * x) + 1) := by
    simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, ← quadraticChar_card_sqrts (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; omega)]
    push_cast
    simp [Finset.sum_boole]
  simp [Finset.sum_add_distrib] at hcard hS
  rw [h4.2, Nat.card_eq_fintype_card]
  zify
  linarith
