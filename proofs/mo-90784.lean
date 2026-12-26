import OMAStatements.S_mo_90784

theorem OMA.solution : type_of% @OMA.S_mo_90784.main := by
  constructor
  · intro z
    refine ⟨?_, fun h => hasSum_geometric_of_norm_lt_one h⟩
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
      ring
  · intro p hp w c s hc
    have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
    have e : ‖c * (p:ℂ)^(-s)‖ = (p:ℝ)^((w:ℝ)/2-s.re) := by
      rw [norm_mul,hc,Complex.norm_natCast_cpow_of_pos (show 0 < p by omega),
        Complex.neg_re,← Real.rpow_add (by positivity),sub_eq_add_neg]
    refine ⟨e,?_,?_⟩
    · intro hs
      have h1 : ‖c * (p:ℂ)^(-s)‖ < 1 := by
        rw [e]
        exact Real.rpow_lt_one_of_one_lt_of_neg h (by linarith)
      exact ⟨h1,hasSum_geometric_of_norm_lt_one h1⟩
    · intro hs
      rw [e,← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt h (by linarith)
