import OMAStatements.S_mo_328328

open OMA.S_mo_328328

theorem OMA.solution : type_of% @OMA.S_mo_328328.main := by
  refine ⟨fun ι _ π dπ A B C _ hdπ => ⟨?_, Finset.sum_congr rfl fun D _ => by ring⟩, fun r s B Ψ dΨx dΨy hBu hmix k a b => congrFun (Matrix.eq_zero_of_mulVec_eq_zero (v := (dΨx · a b)) hBu.ne_zero (funext fun i => ?_)) k, fun r s J Ψ dΨy => ⟨fun hall a b c => ?_, fun hΨ A B C => ?_⟩, fun f df => ⟨fun A B C => ?_, fun k => rfl, fun hf => ⟨inv_mul_cancel₀ hf, rfl⟩⟩⟩
  · unfold jacobi3
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [hdπ D A C, hdπ D C B, hdπ D B A]; ring
  · have h := hmix i a b
    simp [jacobi3, splitBiv, splitDeriv] at h
    exact h
  · have h := hall (.inr a) (.inr b) (.inr c)
    simp [jacobi3, splitBiv, splitDeriv] at h
    exact h
  · cases A <;> cases B <;> cases C <;>
      simp [jacobi3, splitBiv, splitDeriv]
    exact hΨ _ _ _
  · fin_cases A <;> fin_cases B <;> fin_cases C <;> simp [jacobi3, Fin.sum_univ_three, biv3, dbiv3] <;> ring
