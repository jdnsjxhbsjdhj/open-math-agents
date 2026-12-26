import OMAReductions.R_mo_224254_R1_H2_R1

-- Credit: @vavo

open OMA.S_mo_224254 MeasureTheory

private theorem upper : twinConst ≤ 1 := by
  let f := fun p : {p : ℕ // p.Prime ∧ 3 ≤ p} => (1 - 1 / ((p : ℝ) - 1) ^ 2)
  change ∏' p, f p ≤ 1
  by_cases h : Multipliable f
  · apply le_of_tendsto' h.hasProd
    intro s
    have pos (p : {p : ℕ // p.Prime ∧ 3 ≤ p}) : 0 ≤ f p := by
      have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.2
      have hsq : 1 ≤ ((p : ℝ) - 1)^2 := by nlinarith
      exact sub_nonneg.mpr (div_le_self (by norm_num) hsq)
    exact (Finset.prod_le_prod (fun p _ => pos p)
      (fun p _ => show f p ≤ (1 : ℝ) from sub_le_self _ (by positivity))).trans
      (by simp)
  · rw [tprod_eq_one_of_not_multipliable h]

private lemma piece (a b c : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hc : 1 / Real.log a ^ 2 ≤ c) :
    IntervalIntegrable (fun x => 1 / Real.log x ^ 2) volume a b ∧
    (∫ x in a..b, 1 / Real.log x ^ 2) ≤ (b-a)*c := by
  have pos : 0 < Real.log a := Real.log_pos (by linarith)
  have mono (x : ℝ) (hx : x ∈ Set.Icc a b) : Real.log a ≤ Real.log x :=
    Real.log_le_log (by linarith) hx.1
  have hi : IntervalIntegrable (fun x => 1 / Real.log x ^ 2) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine continuousOn_const.div ((continuousOn_id.log ?_).pow 2) ?_
    · intro x hx
      exact ne_of_gt (show 0 < x by linarith [hx.1])
    · intro x hx
      exact pow_ne_zero _ (pos.trans_le (mono x hx)).ne'
  refine ⟨hi, ?_⟩
  have h := intervalIntegral.integral_mono_on hab hi
    (intervalIntegrable_const (c := c)) (fun x hx =>
      (one_div_le_one_div_of_le (pow_pos pos 2)
        (pow_le_pow_left₀ pos.le (mono x hx) 2)).trans hc)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

theorem OMA.solution : OMA.R_mo_224254_R1_H2_R1.H1 := by
  intro n lo hi
  have hn : (100 : ℝ) < n := by exact_mod_cast lo
  have hn' : (n : ℝ) ≤ 400 := by exact_mod_cast hi
  have lg := Real.log_two_gt_d9
  have l8 : 2 < Real.log 8 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith
  have ln : 4 < Real.log (n+2) := by
    have h := Real.log_le_log (show (0:ℝ) < 8^2 by norm_num)
      (show (8:ℝ)^2 ≤ n+2 by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  obtain ⟨i, f⟩ := piece 2 8 3 (by norm_num) (by norm_num)
    (by apply (div_le_iff₀ (by positivity)).mpr; nlinarith)
  obtain ⟨j, g⟩ := piece 8 n (1/4) (by norm_num) (by linarith)
    (by apply (div_le_iff₀ (by positivity)).mpr; nlinarith)
  have pos : 0 ≤ ∫ x in (2:ℝ)..n, 1 / Real.log x ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
  have h := mul_le_mul_of_nonneg_right upper pos
  rw [← intervalIntegral.integral_add_adjacent_intervals i j] at h ⊢
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ n+2 by positivity)
  have low : 10 ≤ Real.sqrt (n+2) := by nlinarith [Real.sqrt_nonneg ((n:ℝ)+2)]
  have high : Real.sqrt (n+2) ≤ 21 := by nlinarith
  have hb : 16 * Real.sqrt (n+2) ≤ Real.log (n+2)^2 * Real.sqrt (n+2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high),
    Nat.cast_nonneg (α := ℝ) (pi2 n)]
