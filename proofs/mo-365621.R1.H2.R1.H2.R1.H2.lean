import OMAReductions.R_mo_365621_R1_H2_R1_H2_R1

-- Credit: @ordinarybob

/-!
Proof of `OMA.R_mo_365621_R1_H2_R1_H2_R1.H2`.
For `16 ≤ N`, let `Q = ⌊N^(1/16)⌋` and `W = Q / N`. We have `1 ≤ Q` and `2 * Q ≤ N`, so
`1 / (2 * N) ≤ W ≤ 1 / 2`. The exponential sum `f(β) = ‖∑_{m=1}^N e(m β)‖` satisfies
`f(β) ≤ N` everywhere and `f(β) ≤ 1 / (2 * |β|)` on `0 < |β| ≤ 1 / 2` via the geometric
series formula and Jordan's inequality `2 * |β| ≤ |sin(π * β)|`. Splitting `[-W, W]` at
`± 1 / (2 * N)` yields `∫_{-W}^{W} f(β) dβ ≤ 1 + log(2 * Q)`.
-/

open MeasureTheory Set

private lemma sqrt4_pos {N : ℕ} (hN : 16 ≤ N) :
    1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) := by
  have h1 : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have h2 : 2 ≤ Nat.sqrt (Nat.sqrt N) := Nat.le_sqrt.mpr (by omega)
  have h3 : 1 ≤ Nat.sqrt (Nat.sqrt (Nat.sqrt N)) := Nat.le_sqrt.mpr (by omega)
  exact Nat.le_sqrt.mpr (by omega)

private lemma two_mul_sqrt4_le {N : ℕ} (hN : 16 ≤ N) :
    2 * Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N))) ≤ N := by
  set s1 := Nat.sqrt N
  set s2 := Nat.sqrt s1
  set s3 := Nat.sqrt s2
  set q := Nat.sqrt s3
  have hq1 : 1 ≤ q := sqrt4_pos hN
  have h1 : q * q ≤ s3 := Nat.sqrt_le _
  have h2 : s3 * s3 ≤ s2 := Nat.sqrt_le _
  have h3 : s2 * s2 ≤ s1 := Nat.sqrt_le _
  have h4 : s1 * s1 ≤ N := Nat.sqrt_le _
  have hle3 : q ≤ s3 := by nlinarith
  have hle2 : s3 ≤ s2 := by nlinarith
  have hle1 : s2 ≤ s1 := by nlinarith
  have hle0 : s1 ≤ N := by nlinarith
  rcases eq_or_lt_of_le hq1 with hq | hq
  · omega
  · nlinarith

private lemma geom_sum_Icc_mul (z : ℂ) (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, z ^ m) * (z - 1) = z ^ (N + 1) - z := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), add_mul, ih]
    ring

private lemma geomSum_norm_le_nat (N : ℕ) (β : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 N,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖ ≤ (N : ℝ) := by
  calc ‖∑ m ∈ Finset.Icc 1 N,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖
      ≤ ∑ m ∈ Finset.Icc 1 N,
          ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have heq : 2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ) =
              ((2 * Real.pi * (m : ℝ) * β : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
    _ = (N : ℝ) := by simp

private lemma norm_exp_sub_one (β : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
  set θ : ℝ := Real.pi * β
  have hfac : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2
    simp only [θ]
    push_cast
    ring
  have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) =
      2 * (Real.sin θ : ℂ) * Complex.I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [hfac, hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]

private lemma geomSum_norm_le_inv (N : ℕ) {β : ℝ} (hpos : 0 < |β|) (hle : |β| ≤ 1 / 2) :
    ‖∑ m ∈ Finset.Icc 1 N,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖ ≤ 1 / (2 * |β|) := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I * (β : ℂ) = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    simp only [z, heq, Complex.norm_exp_ofReal_mul_I]
  have hsum_eq : (∑ m ∈ Finset.Icc 1 N,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))) =
      ∑ m ∈ Finset.Icc 1 N, z ^ m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [z, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum_eq]
  have hmul := geom_sum_Icc_mul z N
  have hnorm_mul : ‖∑ m ∈ Finset.Icc 1 N, z ^ m‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul]
    calc ‖z ^ (N + 1) - z‖
        ≤ ‖z ^ (N + 1)‖ + ‖z‖ := norm_sub_le _ _
      _ = ‖z‖ ^ (N + 1) + ‖z‖ := by rw [norm_pow]
      _ = 2 := by rw [hz_norm]; norm_num
  have hsin_ge : 2 * |β| ≤ |Real.sin (Real.pi * β)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hx0 : 0 ≤ Real.pi * |β| := by positivity
    have hxle : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith
    have hj := Real.mul_le_sin hx0 hxle
    have hsimp : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by
      field_simp [hpi.ne']
    rw [hsimp] at hj
    have hsin_abs : Real.sin (Real.pi * |β|) = |Real.sin (Real.pi * β)| := by
      rcases le_or_gt 0 β with hβ | hβ
      · rw [abs_of_nonneg hβ, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [abs_of_nonneg hβ]))]
      · have hpos_sin : 0 ≤ Real.sin (Real.pi * (-β)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [abs_of_neg hβ])
        rw [abs_of_neg hβ, ← abs_of_nonneg hpos_sin, mul_neg, Real.sin_neg, abs_neg]
    linarith
  have hzm1_ge : 4 * |β| ≤ ‖z - 1‖ := by
    rw [norm_exp_sub_one β]
    linarith
  have hzm1_pos : 0 < ‖z - 1‖ := by linarith
  have h1 : ‖∑ m ∈ Finset.Icc 1 N, z ^ m‖ * (4 * |β|) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hzm1_ge (norm_nonneg _)).trans hnorm_mul
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem OMA.solution : OMA.R_mo_365621_R1_H2_R1_H2_R1.H2 := by
  intro N hN
  set Q : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))
  set W : ℝ := (Q : ℝ) / (N : ℝ)
  set a : ℝ := 1 / (2 * (N : ℝ))
  set f : ℝ → ℝ := fun β =>
    ‖∑ m ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ))‖
  have hQ1 : 1 ≤ Q := sqrt4_pos hN
  have h2Q : 2 * Q ≤ N := two_mul_sqrt4_le hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have ha_pos : 0 < a := by positivity
  have ha_le_W : a ≤ W := by
    simp only [a, W]
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    have hQ1r : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    nlinarith
  have hW_le_half : W ≤ 1 / 2 := by
    simp only [W]
    rw [div_le_iff₀ hN_pos]
    have h2Qr : 2 * (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2Q
    linarith
  have hf_cont : Continuous f := by
    unfold f
    continuity
  have hIcc_eq : (∫ β in Set.Icc (-W) W, f β) = ∫ β in (-W)..W, f β := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]
  rw [hIcc_eq]
  have hsplit1 : (∫ β in (-W)..W, f β) = (∫ β in (-W)..(-a), f β) + (∫ β in (-a)..W, f β) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hsplit2 : (∫ β in (-a)..W, f β) = (∫ β in (-a)..a, f β) + (∫ β in a..W, f β) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  rw [hsplit1, hsplit2]
  have hmid : (∫ β in (-a)..a, f β) ≤ 1 := by
    have hle : (∫ β in (-a)..a, f β) ≤ (∫ _β in (-a)..a, (N : ℝ)) :=
      intervalIntegral.integral_mono_on (by linarith : -a ≤ a)
        (hf_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun β _ => geomSum_norm_le_nat N β)
    have hconst : (∫ _β in (-a)..a, (N : ℝ)) = 1 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      simp only [a]
      field_simp [hN_pos.ne']
      ring
    linarith
  have hright_int : IntervalIntegrable (fun β : ℝ => (1 / 2 : ℝ) * β⁻¹) volume a W := by
    refine IntervalIntegrable.const_mul ?_ (1 / 2 : ℝ)
    refine ContinuousOn.intervalIntegrable_of_Icc ha_le_W ?_
    exact continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le ha_pos hx.1)
  have hright : (∫ β in a..W, f β) ≤ (1 / 2 : ℝ) * Real.log (2 * (Q : ℝ)) := by
    have hle := intervalIntegral.integral_mono_on ha_le_W
      (hf_cont.intervalIntegrable _ _) hright_int fun β hβ => by
        have hβpos : 0 < β := lt_of_lt_of_le ha_pos hβ.1
        have hbound := geomSum_norm_le_inv N (β := β) (by rw [abs_of_pos hβpos]; exact hβpos)
          (by rw [abs_of_pos hβpos]; exact hβ.2.trans hW_le_half)
        rw [abs_of_pos hβpos] at hbound
        calc f β ≤ 1 / (2 * β) := hbound
          _ = (1 / 2 : ℝ) * β⁻¹ := by ring
    have heval : (∫ β in a..W, (1 / 2 : ℝ) * β⁻¹) = (1 / 2 : ℝ) * Real.log (2 * (Q : ℝ)) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos (lt_of_lt_of_le ha_pos ha_le_W)]
      congr 2
      simp only [W, a]
      field_simp [hN_pos.ne']
    linarith
  have hleft_int : IntervalIntegrable (fun β : ℝ => (1 / 2 : ℝ) * (-β)⁻¹) volume (-W) (-a) := by
    refine IntervalIntegrable.const_mul ?_ (1 / 2 : ℝ)
    refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    exact (continuousOn_inv₀.comp continuousOn_neg fun x hx =>
      ne_of_gt (show 0 < -x by linarith [hx.2]))
  have hleft : (∫ β in (-W)..(-a), f β) ≤ (1 / 2 : ℝ) * Real.log (2 * (Q : ℝ)) := by
    have hle := intervalIntegral.integral_mono_on (by linarith : -W ≤ -a)
      (hf_cont.intervalIntegrable _ _) hleft_int fun β hβ => by
        have hβneg : β < 0 := by linarith [hβ.2]
        have hbound := geomSum_norm_le_inv N (β := β) (by rw [abs_of_neg hβneg]; linarith)
          (by rw [abs_of_neg hβneg]; linarith [hβ.1])
        rw [abs_of_neg hβneg] at hbound
        calc f β ≤ 1 / (2 * -β) := hbound
          _ = (1 / 2 : ℝ) * (-β)⁻¹ := by ring
    have heval : (∫ β in (-W)..(-a), (1 / 2 : ℝ) * (-β)⁻¹) = (1 / 2 : ℝ) * Real.log (2 * (Q : ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_neg (fun x : ℝ => x⁻¹),
        neg_neg, neg_neg, integral_inv_of_pos ha_pos (lt_of_lt_of_le ha_pos ha_le_W)]
      congr 2
      simp only [W, a]
      field_simp [hN_pos.ne']
    linarith
  linarith
