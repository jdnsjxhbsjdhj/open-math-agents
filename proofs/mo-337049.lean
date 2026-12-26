import OMAStatements.S_mo_337049

open OMA.S_mo_337049 in
theorem OMA.solution : type_of% @OMA.S_mo_337049.main := by
  intro V W _ _ _ _ X
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hn B ω B' ω'
    constructor
    · intro h
      constructor
      · rw [← sub_eq_zero]
        refine hn _ fun E => ?_
        have := congrArg Complex.re (h 0 E 0)
        simp only [Z] at this
        rw [map_sub]; linarith
      · rw [← sub_eq_zero]
        refine hn _ fun E => ?_
        have := congrArg Complex.im (h 0 E 0)
        simp only [Z] at this
        rw [map_sub]; linarith
    · rintro ⟨h1, h2⟩ r D s
      simp only [Z, X.restrict, h1, h2]
  · intro B ω x y r D s
    have h1 : ∀ (E : V) (c : ℝ), X.ρ (E + c • X.F) = X.ρ E := by
      intro E c; rw [map_add, map_smul, X.fibre, smul_zero, add_zero]
    simp only [Z, X.restrict, h1]
  · intro _ hF
    have h := X.ρ.finrank_range_add_finrank_ker
    have : 0 < Module.finrank ℝ (LinearMap.ker X.ρ) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨X.F, X.fibre⟩, fun e => hF (congrArg Subtype.val e)⟩
    omega
  · intro B ω r D s hω hr hv him
    simp only [Z, mukaiSq, X.restrict] at *
    have hh := X.hodge (X.ρ ω) (D - r • X.ρ B) (by linarith) (by
      rw [map_sub, map_smul, smul_eq_mul, X.symm _ D, X.symm (X.ρ ω) (X.ρ B)]; exact him)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hh
    rw [X.symm (X.ρ B) D] at hh
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have h1 : 2 < r ^ 2 * X.Q (X.ρ ω) (X.ρ ω) := by nlinarith
    have h2 : 0 < 2 * r * (X.Q D (X.ρ B) - s -
        r / 2 * (X.Q (X.ρ B) (X.ρ B) - X.Q (X.ρ ω) (X.ρ ω))) := by nlinarith
    exact (mul_pos_iff_of_pos_left (by linarith)).1 h2
  · intro B ω s h
    simp only [mukaiSq] at h
    apply Complex.ext
    · simp only [Z, X.restrict, Complex.ofReal_re]; linarith
    · simp only [Z, X.restrict, Complex.ofReal_im]; ring
