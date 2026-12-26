import OMAStatements.S_mo_302974

open WittVector DualNumber TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_302974.main := by
  intro p hp
  have : CharP (DualNumber (ZMod p)) p := charP_of_injective_ringHom (f := inlHom _ _) inl_injective p
  have he : (ε : DualNumber (ZMod p)) ^ p = 0 := pow_eq_zero_of_le hp.out.two_le (by simp [pow_two])
  refine ⟨DualNumber (ZMod p), inferInstance, .mk p fun _ => ε, fun h => ?_, ?_⟩
  · simpa using congr((($h).coeff 0).snd)
  rw [mul_comm]
  ext i : 1
  cases i <;> simp [mul_charP_coeff_zero, mul_charP_coeff_succ, he]
