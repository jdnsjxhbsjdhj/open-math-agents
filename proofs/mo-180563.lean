import OMAStatements.S_mo_180563

open OMA.S_mo_180563

theorem OMA.solution : type_of% @OMA.S_mo_180563.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d e f
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hc : c = -a - b := by linarith
      have hd : d = -a - b := by linarith
      have he : e = b := by linarith
      have hf : f = a := by linarith
      subst hc hd he hf
      rfl
    · intro h
      have h2 := congrFun h 2
      have h3 := congrFun h 3
      have h4 := congrFun h 4
      have h5 := congrFun h 5
      simp [plane] at h2 h3 h4 h5
      subst h2 h3 h4 h5
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro a b
    have ha : (a.den : ℝ) ≠ 0 := by exact_mod_cast a.den_nz
    have hb : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_nz
    have hpos : (0 : ℝ) < (a.den : ℝ) * b.den := by
      have : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
      exact_mod_cast this
    refine ⟨((a.den : ℝ) * b.den)⁻¹, inv_pos.2 hpos, a.num * b.den, b.num * a.den, ?_⟩
    have ea : (a : ℝ) = ((a.den : ℝ) * b.den)⁻¹ * ((a.num * b.den : ℤ) : ℝ) := by
      rw [Rat.cast_def]
      push_cast
      field_simp
    have eb : (b : ℝ) = ((a.den : ℝ) * b.den)⁻¹ * ((b.num * a.den : ℤ) : ℝ) := by
      rw [Rat.cast_def]
      push_cast
      field_simp
    rw [ea, eb]
    funext i
    fin_cases i <;> simp [plane] <;> ring
  · intro a b ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - ε / 2 < a + ε / 2 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show b - ε / 2 < b + ε / 2 by linarith)
    refine ⟨q, r, fun i => ?_⟩
    rw [abs_sub_lt_iff]
    fin_cases i <;> simp [plane] <;> constructor <;> linarith
  · intro a b ha hirr t w h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [plane] at h0 h1
    have ht : t ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h0
      exact ha h0
    apply hirr
    refine ⟨w 1 / w 0, ?_⟩
    rw [h0, h1, Rat.cast_div, mul_div_mul_left _ _ ht]
  · rw [div_one]
    exact irrational_sqrt_two
