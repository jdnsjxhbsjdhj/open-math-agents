import OMAStatements.S_arxiv_2001_10447
open OMA.S_arxiv_2001_10447 intervalIntegral

-- The whole difference of integrands is the derivative of (H - H 1)^2 - (h - H 1)^2; integrate it once.
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_10447.main := by
  intro h H a b q W R _ _ _ _ _ _ x y z e u w
  unfold flowForce density
  rw [← sub_eq_iff_eq_add, ← integral_sub, ← integral_const_mul, ← integral_sub,
    integral_eq_sub_of_hasDerivAt_of_le (f := fun p => (H p - H 1) ^ 2 - (h p - H 1) ^ 2) zero_le_one (by fun_prop)]
  · simp [u, w]
  · intro p m
    have n := Set.mem_Icc_of_Ioo m
    cases z p n
    refine (((y p m).sub_const _).pow 2 |>.sub (((x p m).sub_const _).pow 2)).congr_deriv ?_
    simp [e p n]
    field
  all_goals
    apply ContinuousOn.intervalIntegrable_of_Icc
    simp
    fun_prop (disch := intro p m; cases z p m; positivity)
