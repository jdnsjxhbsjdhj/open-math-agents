import OMAStatements.S_mo_320437

theorem OMA.solution : type_of% @OMA.S_mo_320437.main := by
  refine ⟨fun K _ M => ?_, fun H _ => ?_, ?_,
    fun _ _ _ _ _ pkt => ⟨(Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm,
      fun π => ⟨pkt π, rfl, fun ρ h => h.symm⟩⟩⟩
  · have h := Set.ext_iff.1 (Matrix.center_eq_range K) M
    rw [Semigroup.mem_center_iff] at h
    simpa [eq_comm, Matrix.smul_one_eq_diagonal] using h
  · ext g
    simp [Subgroup.mem_center_iff, MulEquiv.ext_iff, eq_mul_inv_iff_mul_eq, eq_comm]
  · intro x y nr
    refine ⟨by simp [nr]; ring, fun h => ?_, fun h => by simp [h, nr]⟩
    dsimp only [nr] at h
    ext <;> simp <;> nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
