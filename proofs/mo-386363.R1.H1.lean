import OMAReductions.R_mo_386363_R1

-- Step H1 of reduction R1 for mo-386363. Credit: @bigdegenenergy.

namespace OMA.P_mo_386363_R1_H1

open OMA.S_mo_386363

lemma psqrt_sq (z : ℂ) : principalSqrt z ^ 2 = z := by
  simp [principalSqrt]

lemma psqrt_re (z : ℂ) : 0 ≤ (principalSqrt z).re := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [principalSqrt]
  rw [principalSqrt, Complex.cpow_def_of_ne_zero hz, Complex.exp_re, mul_one_div,
    Complex.div_ofNat_im]
  exact mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Complex.neg_pi_lt_log_im z]) (by linarith [Complex.log_im_le_pi z]))

lemma step {c : ℝ} {p : ℂ × ℂ} (hc : 0 < c) (hA : c ≤ p.1.re) (hB : c ≤ p.2.re) :
    (c ≤ (agpStep p).1.re ∧ c ≤ (agpStep p).2.re) ∧
      ‖(agpStep p).1 - (agpStep p).2‖ ≤ ‖p.1 - p.2‖ / 2 ∧
      p.1 - (agpStep p).1 = (p.1 - p.2) / 2 ∧ agoStep p = agpStep p := by
  obtain ⟨A, B⟩ := p
  have hx := psqrt_sq A
  have hy := psqrt_sq B
  have h1 := psqrt_re A
  have h2 := psqrt_re B
  simp only [agoStep, agpStep, optimalSqrt, IsRightChoice] at *
  have h0 : c ≤ ((A + B) / 2).re := by simp; linarith
  set x := principalSqrt A
  set y := principalSqrt B
  clear_value x y
  subst hx hy
  simp only [sq, Complex.mul_re] at hA hB
  obtain ⟨h3, h4⟩ := abs_lt_of_sq_lt_sq' (by nlinarith : x.im ^ 2 < x.re ^ 2) h1
  obtain ⟨h5, h6⟩ := abs_lt_of_sq_lt_sq' (by nlinarith : y.im ^ 2 < y.re ^ 2) h2
  have G1 : 0 < (x * y).re := by rw [Complex.mul_re]; nlinarith
  have G3 : ‖x - y‖ < ‖x + y‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  rw [← mul_pow, principalSqrt, one_div, Complex.sq_cpow_two_inv G1]
  simp only [show (x ^ 2 + y ^ 2) / 2 - x * y = (x - y) ^ 2 / 2 by ring,
    show (x ^ 2 + y ^ 2) / 2 + x * y = (x + y) ^ 2 / 2 by ring,
    show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, norm_div, norm_pow, norm_mul, Complex.norm_two]
  refine ⟨⟨h0, ?_⟩, by nlinarith [norm_nonneg (x - y)], by ring,
    by rw [if_pos (Or.inl (by nlinarith [norm_nonneg (x - y)]))]⟩
  rw [Complex.mul_re] at G1 ⊢
  nlinarith [sq_nonneg (x.re * y.im - x.im * y.re), mul_le_mul hA hB hc.le (by linarith)]

end OMA.P_mo_386363_R1_H1

open OMA.S_mo_386363 OMA.P_mo_386363_R1_H1 in
theorem OMA.solution : OMA.R_mo_386363_R1.H1 := by
  intro a b _ _ _ _ hra hrb
  set P := agpSeq a b with hP
  have hc : 0 < min a.re b.re := lt_min hra hrb
  have hs : ∀ n, P (n + 1) = agpStep (P n) := fun n =>
    Function.iterate_succ_apply' _ _ _
  have hg : ∀ n, (min a.re b.re ≤ (P n).1.re ∧ min a.re b.re ≤ (P n).2.re) ∧
      ‖(P n).1 - (P n).2‖ ≤ ‖a - b‖ / 2 ^ n ∧ agoSeq a b n = P n := by
    intro n
    induction n with
    | zero => exact ⟨⟨min_le_left _ _, min_le_right _ _⟩, by simp [hP, agpSeq], rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, -, h3⟩ := step hc ih.1.1 ih.1.2
      rw [hs, pow_succ, ← div_div]
      refine ⟨h1, by linarith [ih.2.1], ?_⟩
      rw [← h3, ← ih.2.2]
      exact Function.iterate_succ_apply' _ _ _
  have hseq : agoSeq a b = P := funext fun n => (hg n).2.2
  have hd : ∀ n, dist (P n).1 (P (n + 1)).1 ≤ ‖a - b‖ / 2 / 2 ^ n := fun n => by
    rw [hs, dist_eq_norm, (step hc (hg n).1.1 (hg n).1.2).2.2.1, norm_div, Complex.norm_two,
      div_right_comm]
    linarith [(hg n).2.1]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hd)
  have hB : Filter.Tendsto (fun n => (P n).2) Filter.atTop (nhds L) := by
    simpa using hL.sub (squeeze_zero_norm (fun n => (hg n).2.1)
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)))
  have hL0 := Complex.ne_zero_of_re_pos (hc.trans_le
    (ge_of_tendsto' ((Complex.continuous_re.tendsto L).comp hL) fun n => (hg n).1.1))
  have H : ∀ n, inPrincipalHalfPlane (agoSeq a b n).2 := fun n =>
    hseq ▸ Or.inl (hc.trans_le (hg n).1.2)
  exact ⟨L, L, hL0, hL0, ⟨hL, hB⟩, hseq ▸ ⟨hL, hB⟩, iff_of_true rfl ⟨H 1, H _⟩,
    iff_of_true rfl fun n _ => H n⟩
