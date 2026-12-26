import OMAStatements.S_mo_379289

theorem OMA.solution : type_of% @OMA.S_mo_379289.main := by
  intro G H _ _ _ b a hb ho _ha
  classical
  have eq (n : ℕ) : (∑' g, ‖a n g‖ ^ 2 * ‖b g - b 1‖ ^ 2) =
      (∑' g : {g : G // g ≠ 1}, ‖a n g‖ ^ 2) * 2 := by
    rw [← tsum_mul_right]
    refine Eq.trans ?_ (tsum_subtype {g : G | g ≠ 1} (fun g => ‖a n g‖ ^ 2 * 2)).symm
    apply tsum_congr
    intro g
    by_cases hg : g = 1
    · subst g
      simp
    · rw [Set.indicator_of_mem (show g ∈ {g : G | g ≠ 1} from hg)]
      rw [norm_sub_sq_real, hb, hb, ho g hg]
      ring
  simp_rw [eq]
  constructor
  · intro h
    simpa only [mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0), zero_div] using h.div_const (2 : ℝ)
  · intro h
    simpa using h.mul_const (2 : ℝ)
