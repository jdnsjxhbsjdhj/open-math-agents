import OMAStatements.S_mo_477489

theorem OMA.solution : type_of% @OMA.S_mo_477489.main := by
  intro C _ _
  intro sq
  have ker (c : C) : c ∈ sq.ker ↔ c^2 = 1 := Iff.rfl
  refine ⟨ker, ?_, ?_, ?_⟩
  · have a := Subgroup.card_eq_card_quotient_mul_card_subgroup sq.ker
    have b := Subgroup.card_eq_card_quotient_mul_card_subgroup sq.range
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange sq).toEquiv,
      Nat.mul_comm] at a
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (a.symm.trans b)
  · intro c
    refine ⟨(Equiv.mulLeft _).bijective, ?_⟩
    intro d
    have e : (QuotientGroup.mk (c^2) : C ⧸ sq.range) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨c, rfl⟩
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, e, inv_one, one_mul]
  · intro c d
    rw [ker, mul_pow, inv_pow, mul_inv_eq_one]
    constructor
    · intro h
      simpa using h 1
    · intro h x
      rw [h]
