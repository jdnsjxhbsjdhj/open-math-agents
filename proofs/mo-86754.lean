import OMAStatements.S_mo_86754

-- Source: https://mathoverflow.net/questions/86754
-- Credit: @Kay0k1

theorem OMA.solution : type_of% @OMA.S_mo_86754.main := by
  intro a b N h F
  refine ⟨fun x => ?_, (Set.finite_Iio N).subset fun n hn => by by_contra e; simp_all⟩
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (by simp)
