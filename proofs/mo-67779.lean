import OMAStatements.S_mo_67779


theorem OMA.solution : type_of% @OMA.S_mo_67779.main := by
  exact ⟨fun p hp n k a b => hp.dvd_choose_pow a.ne' b.ne, fun p _ n => by simp [add_pow_char_pow], fun p n _ => ⟨by simp [Nat.card_prod, two_mul, pow_add], fun x => ⟨(x, 0), rfl⟩, (Nat.card_congr ⟨fun x => x.1.2, fun y => ⟨(0, y), by simp [RingHom.mem_ker]⟩, fun x => Subtype.ext (Prod.ext (.symm x.2) rfl), fun y => rfl⟩).trans (Nat.card_zmod _)⟩, fun p _ ι s f C hC h => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h⟩
