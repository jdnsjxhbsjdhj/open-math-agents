import OMAStatements.S_mo_282460

open OMA.S_mo_282460
open Filter

private theorem angle_pos (q : ℕ) (hq : 3 ≤ q) : 0 < Real.pi / (q : ℝ) := by
  exact div_pos Real.pi_pos (by exact_mod_cast (show 0 < q by omega))

private theorem angle_lt (q : ℕ) (hq : 3 ≤ q) : Real.pi / (q : ℝ) < Real.pi / 2 := by
  have h : (2 : ℝ) < q := by exact_mod_cast (show 2 < q by omega)
  exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) h

private theorem cos_pos_q (q : ℕ) (hq : 3 ≤ q) : 0 < Real.cos (Real.pi / q) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_pos q hq, Real.pi_pos], angle_lt q hq⟩

private theorem sine_pos_q (q : ℕ) (hq : 3 ≤ q) : 0 < Real.sin (Real.pi / q) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos q hq) (by linarith [angle_lt q hq, Real.pi_pos])

private theorem j_five : jIndex 5 = (3 + Real.sqrt 5) / 2 := by
  unfold jIndex
  rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.cos_pi_div_five]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private theorem j_mono (a b : ℕ) (ha : 3 ≤ a) (hab : a < b) :
    jIndex a < jIndex b ∧ jIndex b < 4 := by
  have hb : 3 ≤ b := by omega
  have hc : Real.pi / (b : ℝ) < Real.pi / (a : ℝ) :=
    div_lt_div_of_pos_left Real.pi_pos (by exact_mod_cast (show 0 < a by omega))
      (by exact_mod_cast hab)
  have hcos := Real.strictAntiOn_cos
    (show Real.pi / (b : ℝ) ∈ Set.Icc 0 Real.pi from
      ⟨(angle_pos b hb).le, by linarith [angle_lt b hb, Real.pi_pos]⟩)
    (show Real.pi / (a : ℝ) ∈ Set.Icc 0 Real.pi from
      ⟨(angle_pos a ha).le, by linarith [angle_lt a ha, Real.pi_pos]⟩) hc
  have hlt : Real.cos (Real.pi / (b : ℝ)) < 1 := by
    simpa using Real.strictAntiOn_cos (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from
      ⟨le_rfl, Real.pi_pos.le⟩) (show Real.pi / (b : ℝ) ∈ Set.Icc 0 Real.pi from
      ⟨(angle_pos b hb).le, by linarith [angle_lt b hb, Real.pi_pos]⟩) (angle_pos b hb)
  unfold jIndex
  constructor
  · nlinarith [mul_pos (sub_pos.mpr hcos) (add_pos (cos_pos_q b hb) (cos_pos_q a ha))]
  · nlinarith [mul_pos (sub_pos.mpr hlt) (show 0 < 1 + Real.cos (Real.pi / (b : ℝ)) by
      linarith [cos_pos_q b hb])]

private theorem cheb_formula (n : ℕ) (x : ℝ) (hx : Real.sin x ≠ 0) :
    chebU n (2 * Real.cos x) = Real.sin ((n + 1 : ℕ) * x) / Real.sin x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU, hx]
  | one =>
    norm_num [chebU, Real.sin_two_mul]
    field_simp
  | more n ih₀ ih₁ =>
    rw [chebU, ih₀, ih₁]
    push_cast
    have ha : ((n : ℝ) + 2 + 1) * x = ((n + 1 + 1 : ℝ) * x) + x := by ring
    have hb : ((n : ℝ) + 1) * x = ((n + 1 + 1 : ℝ) * x) - x := by ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    field_simp <;> ring

private theorem wenzl_scaled (n : ℕ) (t : ℝ) (ht : t ≠ 0) :
    wenzl n (t ^ 2)⁻¹ = chebU n t / t ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wenzl, chebU]
  | one => simp [wenzl, chebU, ht]
  | more n h₀ h₁ =>
    rw [wenzl, h₀, h₁, chebU]
    simp only [pow_succ]
    field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_282460.main := by
  have h3 : jIndex 3 = 1 := by norm_num [jIndex, Real.cos_pi_div_three]
  have h4 : jIndex 4 = 2 := by
    norm_num [jIndex, Real.cos_pi_div_four, div_pow, Real.sq_sqrt]
  have h6 : jIndex 6 = 3 := by
    norm_num [jIndex, Real.cos_pi_div_six, div_pow, Real.sq_sqrt]
  have hzero (q : ℕ) (hq : 3 ≤ q) : Real.sin (((q - 1 + 1 : ℕ) : ℝ) * (Real.pi / q)) = 0 := by
    rw [Nat.sub_add_cancel (show 1 ≤ q by omega), mul_div_cancel₀]
    · exact Real.sin_pi
    · exact_mod_cast (show q ≠ 0 by omega)
  refine ⟨⟨h3, h4, j_five, h6⟩, j_mono, ?_, ?_, cheb_formula, ?_, ?_⟩
  · have h : Tendsto (fun q : ℕ => Real.pi / (q : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul Real.pi
    change Tendsto (fun q : ℕ => 4 * Real.cos (Real.pi / (q : ℝ)) ^ 2) atTop (nhds 4)
    simpa only [Real.cos_zero, one_pow, mul_one, Function.comp_apply] using
      ((Real.continuous_cos.tendsto 0).comp h |>.pow 2).const_mul 4
  · intro q hq
    constructor
    · rintro ⟨m, hm⟩
      by_contra hn
      by_cases hq6 : q ≤ 6
      · have hq5 : q = 5 := by omega
        subst q
        have hlo := (j_mono 4 5 (by decide) (by decide)).1
        have hhi := (j_mono 5 6 (by decide) (by decide)).1
        rw [h4, hm] at hlo
        rw [h6, hm] at hhi
        have hL : (2 : ℤ) < m := by exact_mod_cast hlo
        have hU : m < (3 : ℤ) := by exact_mod_cast hhi
        omega
      · have ⟨hlo, hhi⟩ := j_mono 6 q (by decide) (by omega)
        rw [h6, hm] at hlo
        rw [hm] at hhi
        have hL : (3 : ℤ) < m := by exact_mod_cast hlo
        have hU : m < (4 : ℤ) := by exact_mod_cast hhi
        omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, by simpa using h3⟩
      · exact ⟨2, by simpa using h4⟩
      · exact ⟨3, by simpa using h6⟩
  · intro q hq
    rw [cheb_formula _ _ (sine_pos_q q hq).ne', hzero q hq, zero_div]
  · intro q hq
    have hf (n : ℕ) := wenzl_scaled n (2 * Real.cos (Real.pi / q))
      (mul_pos (by norm_num) (cos_pos_q q hq)).ne'
    have hj : jIndex q = (2 * Real.cos (Real.pi / q)) ^ 2 := by unfold jIndex; ring
    have hF (n : ℕ) : wenzl n (jIndex q)⁻¹ =
        Real.sin ((n + 1 : ℕ) * (Real.pi / q)) /
          ((2 * Real.cos (Real.pi / q)) ^ n * Real.sin (Real.pi / q)) := by
      rw [hj, hf, cheb_formula _ _ (sine_pos_q q hq).ne', div_div, mul_comm (Real.sin _) _]
    refine ⟨hF, ?_, ?_⟩
    · intro n hn
      rw [hF]
      have hcast : ((n + 1 : ℕ) : ℝ) < q := by exact_mod_cast (show n + 1 < q by omega)
      have hcastpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      have ha := angle_pos q hq
      have hb : (q : ℝ) * (Real.pi / q) = Real.pi := by
        exact mul_div_cancel₀ _ (by exact_mod_cast (show q ≠ 0 by omega))
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hcastpos ha)
        (calc
          _ < (q : ℝ) * (Real.pi / q) := mul_lt_mul_of_pos_right hcast ha
          _ = Real.pi := hb))
        (mul_pos (pow_pos (mul_pos (by norm_num) (cos_pos_q q hq)) _) (sine_pos_q q hq))
    · rw [hF, hzero q hq, zero_div]
