import OMAReductions.R_wp_rational_dense_problem_R1

open OMA.S_wp_rational_dense_problem

private lemma mk_rat_dist {xr yr a b d : ℚ} (hd : 0 ≤ d)
    (heq : (xr - a) ^ 2 + (yr - b) ^ 2 = d ^ 2) :
    HasRationalDistance (xr : ℝ) (yr : ℝ) (a : ℝ) (b : ℝ) := by
  refine ⟨d, ?_⟩
  have hcast : ((xr : ℝ) - (a : ℝ)) ^ 2 + ((yr : ℝ) - (b : ℝ)) ^ 2 = (d : ℝ) ^ 2 := by
    exact_mod_cast heq
  rw [hcast]
  exact Real.sqrt_sq (by exact_mod_cast hd)

theorem OMA.solution : OMA.R_wp_rational_dense_problem_R1.H1 := by
  refine ⟨fun xr yr d₀₀ d₁₀ d₀₁ d₁₁ h0 h1 h2 h3 e0 e1 e2 e3 => ?_, fun x y h00 h10 h01 => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using mk_rat_dist (a := 0) (b := 0) h0 (by simpa using e0)
    · simpa using mk_rat_dist (a := 1) (b := 0) h1 (by simpa using e1)
    · simpa using mk_rat_dist (a := 0) (b := 1) h2 (by simpa using e2)
    · simpa using mk_rat_dist (a := 1) (b := 1) h3 e3
  · rcases h00 with ⟨q₀₀, hq₀₀⟩
    rcases h10 with ⟨q₁₀, hq₁₀⟩
    rcases h01 with ⟨q₀₁, hq₀₁⟩
    have hs00 : x ^ 2 + y ^ 2 = (q₀₀ : ℝ) ^ 2 := by
      have hnn : 0 ≤ (x - 0) ^ 2 + (y - 0) ^ 2 := by positivity
      have hsq := congrArg (· ^ 2) hq₀₀
      rw [Real.sq_sqrt hnn] at hsq
      linarith
    have hs10 : (x - 1) ^ 2 + y ^ 2 = (q₁₀ : ℝ) ^ 2 := by
      have hnn : 0 ≤ (x - 1) ^ 2 + (y - 0) ^ 2 := by positivity
      have hsq := congrArg (· ^ 2) hq₁₀
      rw [Real.sq_sqrt hnn] at hsq
      linarith
    have hs01 : x ^ 2 + (y - 1) ^ 2 = (q₀₁ : ℝ) ^ 2 := by
      have hnn : 0 ≤ (x - 0) ^ 2 + (y - 1) ^ 2 := by positivity
      have hsq := congrArg (· ^ 2) hq₀₁
      rw [Real.sq_sqrt hnn] at hsq
      linarith
    refine ⟨(1 + q₀₀ ^ 2 - q₁₀ ^ 2) / 2, (1 + q₀₀ ^ 2 - q₀₁ ^ 2) / 2, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
