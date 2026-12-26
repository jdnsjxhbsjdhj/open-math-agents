import OMAStatements.S_mo_129814
open MvPolynomial Fin

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129814.main) := by
  intro h
  have x := isHomogeneous_X (σ := Fin 3) ℂ
  have ⟨s, a, b, _⟩ := h _ (((x 0).pow 2).add ((x 1).mul (x 2))) (fun v _ _ => by simp_all [funext_iff, forall_fin_succ, exists_fin_succ, pderiv_X]; tauto) (by simp) ![1, 0] (fun i => by fin_cases i <;> simp [sum_univ_two, pderiv_X]; ring)
  simpa [b, pderiv_X] using congrArg (eval ![0, 1, 1]) (a 0)
