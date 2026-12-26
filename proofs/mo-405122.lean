import OMAStatements.S_mo_405122

open OMA.S_mo_405122 in
theorem OMA.solution : type_of% @OMA.S_mo_405122.main := by
  and_intros
  intro M hd h1 h2
  rw [M.eta_fin_two] at *
  simp [pauli1, pauli2, mul_comm] at *
  simpa [Matrix.one_fin_two, mul_self_eq_one_iff, h1.1,
    CharZero.eq_neg_self_iff.1 (h1.1.1 ▸ h2.1.1)] using hd
  · intro e
    and_intros <;> intro h <;>
      rw [← Units.coe_neg_one, ← Matrix.coe_units_zpow, h.neg_one_zpow]
    rfl
  iterate 7 intros; norm_num [*, pauli1, pauli2, ← Matrix.ext_iff, Fin.forall_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, -Matrix.cons_mul]
  intro e
  have h φ : HasDerivAt (abCS e) (e * φ) φ :=
    ((hasDerivAt_pow 2 φ).const_mul (e / 2 : ℝ)).congr_deriv (by ring_nf)
  simp +contextual [h, ↓(h _).deriv]
