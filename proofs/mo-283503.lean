import OMAStatements.S_mo_283503

open OMA.S_mo_283503

theorem OMA.solution : type_of% @OMA.S_mo_283503.main := by
  constructor
  · intro p a _ hp ha
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
    have hsn := Real.sqrt_nonneg (p : ℝ)
    have hs₂ : 2 < Real.sqrt (p : ℝ) := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 + Real.sqrt (p : ℝ) by positivity)]
    have hlt : 2 * Real.sqrt (p : ℝ) < (p : ℝ) := by
      nlinarith [mul_pos (show 0 < Real.sqrt (p : ℝ) by linarith) (sub_pos.mpr hs₂)]
    constructor
    · rintro ⟨b, rfl⟩
      by_contra h
      have hb : b ≠ 0 := fun hz => h (by simp [hz])
      have hbZ : (1 : ℤ) ≤ |b| := by
        have hbpos := abs_pos.mpr hb
        omega
      have hbR : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast hbZ
      push_cast at ha
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ p by positivity)] at ha
      have hmul := mul_le_mul_of_nonneg_left hbR (show (0 : ℝ) ≤ p by positivity)
      linarith
    · rintro rfl
      exact dvd_zero _
  constructor
  · intro g q c h hc
    simpa [hc] using h 0 (Nat.zero_le g)
  · intro P Q _ _ hP hQ
    have hsum := hP.add hQ
    rw [add_zero] at hsum
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) hsum
    have hsub :
        (Finset.range N).filter (fun n => ¬ (P n ∧ Q n)) ⊆
          (Finset.range N).filter (fun n => ¬ P n) ∪
          (Finset.range N).filter (fun n => ¬ Q n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
      rcases not_and_or.mp hn.2 with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, h⟩
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard
