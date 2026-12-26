import OMAStatements.S_mo_294752

/-!
Source: https://mathoverflow.net/questions/294752
Credit: @Kay0k1

Exact finite-size computation for the mean Euler characteristic of black cells in square-lattice site percolation, taken as vertices minus nearest-neighbour edges plus two-by-two faces: its mean on an L by L grid is the explicit quartic in p, and for every L at least 100 its only positive inflection point satisfies p^2 = L / (3 (L - 1)) and lies strictly between 0.577 and 0.581, converging to 1/sqrt 3 and staying away from the numerical site threshold 0.5927. The quartic mean is taken as the definition (the probabilistic expectation is not derived), and the cluster-count difference N_B - N_W of the cited paper may use another connectivity convention, for which nothing is proved.
-/

open OMA.S_mo_294752 in
theorem OMA.solution : type_of% @OMA.S_mo_294752.main := by
  intro L hL p hp h
  have hL' : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have d1 : deriv (meanEuler L) = fun x : ℝ =>
      (L : ℝ) ^ 2 - 4 * (L : ℝ) * ((L : ℝ) - 1) * x + 4 * ((L : ℝ) - 1) ^ 2 * x ^ 3 := by
    funext x
    have h1 : HasDerivAt (fun y : ℝ => (L : ℝ) ^ 2 * y) ((L : ℝ) ^ 2 * 1) x :=
      (hasDerivAt_id x).const_mul _
    have h2 : HasDerivAt (fun y : ℝ => 2 * (L : ℝ) * ((L : ℝ) - 1) * y ^ 2)
        (2 * (L : ℝ) * ((L : ℝ) - 1) * ((2 : ℕ) * x ^ (2 - 1))) x :=
      (hasDerivAt_pow 2 x).const_mul _
    have h4 : HasDerivAt (fun y : ℝ => ((L : ℝ) - 1) ^ 2 * y ^ 4)
        (((L : ℝ) - 1) ^ 2 * ((4 : ℕ) * x ^ (4 - 1))) x :=
      (hasDerivAt_pow 4 x).const_mul _
    have hd : HasDerivAt (meanEuler L) _ x := (h1.sub h2).add h4
    rw [hd.deriv]
    push_cast
    ring
  have d2 : deriv (deriv (meanEuler L)) p =
      -(4 * (L : ℝ) * ((L : ℝ) - 1)) + 12 * ((L : ℝ) - 1) ^ 2 * p ^ 2 := by
    rw [d1]
    have h1 : HasDerivAt (fun y : ℝ => 4 * (L : ℝ) * ((L : ℝ) - 1) * y)
        (4 * (L : ℝ) * ((L : ℝ) - 1) * 1) p :=
      (hasDerivAt_id p).const_mul _
    have h3 : HasDerivAt (fun y : ℝ => 4 * ((L : ℝ) - 1) ^ 2 * y ^ 3)
        (4 * ((L : ℝ) - 1) ^ 2 * ((3 : ℕ) * p ^ (3 - 1))) p :=
      (hasDerivAt_pow 3 p).const_mul _
    have hd : HasDerivAt (fun x : ℝ =>
        (L : ℝ) ^ 2 - 4 * (L : ℝ) * ((L : ℝ) - 1) * x + 4 * ((L : ℝ) - 1) ^ 2 * x ^ 3) _ p :=
      ((hasDerivAt_const p ((L : ℝ) ^ 2)).sub h1).add h3
    rw [hd.deriv]
    push_cast
    ring
  rw [d2] at h
  have hpos : (0 : ℝ) < (L : ℝ) - 1 := by linarith
  have hk : 3 * ((L : ℝ) - 1) * p ^ 2 = (L : ℝ) := by
    have : 4 * ((L : ℝ) - 1) * (3 * ((L : ℝ) - 1) * p ^ 2 - (L : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]
    linarith
  · by_contra hc
    push_neg at hc
    have hsq : p ^ 2 ≤ (577 / 1000) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 3 * ((L : ℝ) - 1) by linarith)
    nlinarith
  · by_contra hc
    push_neg at hc
    have hsq : (581 / 1000) ^ 2 ≤ p ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 3 * ((L : ℝ) - 1) by linarith)
    nlinarith
