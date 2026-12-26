import OMAStatements.S_mo_448348

open OMA.S_mo_448348

theorem OMA.solution : type_of% @OMA.S_mo_448348.main := by
  intro K _ _ d c
  classical
  let e : points K d c ≃ Kˣ × (Fin d → K) :=
    { toFun := fun p => (⟨p.val.1, p.val.2.1, p.property.1,
        (mul_comm _ _).trans p.property.1⟩, p.val.2.2.1)
      invFun := fun u => ⟨(u.1.val, u.1.inv, u.2, 0), u.1.val_inv, rfl⟩
      left_inv := by
        rintro ⟨⟨x,y,z,w⟩, h, hw⟩
        change w = 0 at hw
        subst w
        rfl
      right_inv := by intro u; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_units, Fintype.card_fun, Fintype.card_fin, pow_succ,
    ← Nat.succ_mul, show (Fintype.card K - 1).succ = Fintype.card K by have := Fintype.card_pos (α := K); omega, mul_comm]
