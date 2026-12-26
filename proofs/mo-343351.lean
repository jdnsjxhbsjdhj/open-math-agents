import OMAStatements.S_mo_343351
open OMA.S_mo_343351 PresentedGroup
-- For p = 2, q = 3, m = r = 1 the generators commute, so (b a)^3 = a and (b a)^4 = b and the group is cyclic.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343351.main) := fun H ↦ by
  apply H 2 3 1 1 <;> try decide
  let o := of (rels := rels 2 3 1 1)
  have ⟨a, b, c⟩ : o 0 ^ 2 = 1 ∧ o 1 ^ 3 = 1 ∧ Commute (o 1) (o 0) := ⟨one_of_mem (.inl rfl), one_of_mem (.inr (.inl rfl)), Commute.inv_left_iff.1 (mul_inv_eq_one.1 (one_of_mem (.inr (.inr rfl))))⟩
  use o 1 * o 0, fun x ↦ (Subgroup.closure_le (.zpowers _)).2 ?_ ((closure_range_of _).ge ⟨⟩)
  rintro _ ⟨i, rfl⟩
  use 3 + i.1
  fin_cases i <;> simp_all [c.mul_zpow, pow_succ, o]
