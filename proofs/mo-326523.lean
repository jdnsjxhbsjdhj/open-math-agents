import OMAStatements.S_mo_326523

open OMA.S_mo_326523

open Real Set Filter Topology Complex

lemma f_real (x : ℝ) : f x = (((3 : ℝ) ^ x - (2 : ℝ) ^ x + x ^ 2 / 6 : ℝ) : ℂ) := by
  unfold f
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  push_cast
  ring_nf

lemma f_diff : Differentiable ℂ f := by
  unfold f; fun_prop

lemma f_an : AnalyticOnNhd ℂ f univ := fun z _ => f_diff.analyticAt z

lemma f_hasDeriv (z : ℂ) : HasDerivAt f
    (Complex.exp (z * Real.log 3) * Real.log 3 - Complex.exp (z * Real.log 2) * Real.log 2
      + z / 3) z := by
  have h3 := ((hasDerivAt_id z).mul_const ((Real.log 3 : ℝ) : ℂ)).cexp
  have h2 := ((hasDerivAt_id z).mul_const ((Real.log 2 : ℝ) : ℂ)).cexp
  have hq := (hasDerivAt_pow 2 z).div_const (6:ℂ)
  simp only [id, one_mul] at h3 h2
  refine ((h3.sub h2).add hq).congr_deriv ?_
  push_cast; ring

lemma f_order_ne_top (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  intro h
  have h0 : ∀ᶠ w in 𝓝 z, f w = 0 := analyticOrderAt_eq_top.mp h
  have := f_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ z) h0
  have h1 := this (mem_univ (0:ℂ))
  have h2 := this (mem_univ (1:ℂ))
  have e : f 1 = ((7/6 : ℝ) : ℂ) := by
    have := f_real 1
    norm_num at this ⊢
    exact this
  rw [e] at h2
  norm_num at h2

lemma finite_zeros_bounded (R : ℝ) : (Metric.closedBall (0:ℂ) R ∩ {z | f z = 0}).Finite := by
  by_contra hinf
  obtain ⟨z, _, hz⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_closedBall (0:ℂ) R) inter_subset_left
  have hfr : ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
    have := accPt_iff_frequently_nhdsNE.mp hz
    exact this.mono fun w hw => hw.2
  have := f_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ z) hfr
  have h1 : analyticOrderAt f z = ⊤ :=
    analyticOrderAt_eq_top.mpr (Filter.Eventually.of_forall fun w => this (mem_univ w))
  exact f_order_ne_top z h1

lemma norm_exp_log (z : ℂ) (a : ℝ) : ‖Complex.exp (z * (a:ℂ))‖ = Real.exp (z.re * a) := by
  rw [Complex.norm_exp]; congr 1; simp

set_option maxHeartbeats 1000000 in
lemma mult_bounded : ∃ R : ℝ, ∀ z : ℂ, f z = 0 → deriv f z = 0 → ‖z‖ ≤ R := by
  set a := Real.log 2 with ha
  set b := Real.log 3 with hb
  have a0 : 0 < a := Real.log_pos (by norm_num)
  have ab : a < b := Real.log_lt_log (by norm_num) (by norm_num)
  have b0 : 0 < b := a0.trans ab
  set d := b - a with hd
  have d0 : 0 < d := by linarith
  set M := (b/6 + 1/3) / d with hM
  have M0 : 0 < M := by positivity
  set m := M + 1/6 with hm
  set K := (|Real.log m| + |Real.log M| + |Real.log 12|) / d with hK
  refine ⟨max (max 4 (12 * M)) (Real.exp ((a * K + Real.log 12) / 2)), fun z hf hf' => ?_⟩
  by_contra hcon
  push Not at hcon
  have r1 : 4 < ‖z‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hcon
  have r2 : 12 * M < ‖z‖ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hcon
  have r3 : Real.exp ((a * K + Real.log 12) / 2) < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hcon
  set r := ‖z‖ with hr
  have r0 : 0 < r := by linarith
  have e1 : Complex.exp (z * b) - Complex.exp (z * a) + z^2/6 = 0 := hf
  have e2 : Complex.exp (z * b) * b - Complex.exp (z * a) * a + z/3 = 0 := by
    rw [← (f_hasDeriv z).deriv]; exact hf'
  have eB : Complex.exp (z * a) * (d:ℂ) = (b:ℂ) * z^2/6 - z/3 := by
    rw [hd]; push_cast; linear_combination e2 - (b:ℂ) * e1
  have eA : Complex.exp (z * b) = Complex.exp (z * a) - z^2/6 := by linear_combination e1
  have nB := congrArg (fun w : ℂ => ‖w‖) eB
  simp only [norm_mul, norm_exp_log, Complex.norm_real, Real.norm_eq_abs, abs_of_pos d0] at nB
  have n6 : ‖(b:ℂ) * z^2/6‖ = b * r^2 / 6 := by
    simp [abs_of_pos b0, hr]
  have n3 : ‖z/3‖ = r/3 := by simp [hr]
  have n62 : ‖z^2/6‖ = r^2/6 := by simp [hr]
  have rr : r ≤ r^2 := by nlinarith
  set B := Real.exp (z.re * a) with hB
  set A := Real.exp (z.re * b) with hA
  have B_up : B ≤ M * r^2 := by
    have : B * d ≤ (b/6 + 1/3) * r^2 := by
      rw [nB]
      refine (norm_sub_le _ _).trans ?_
      rw [n6, n3]; nlinarith
    rw [hM, div_mul_eq_mul_div, le_div_iff₀ d0]; exact this
  have B_lo : r^2 / 12 ≤ B * (d / b) := by
    have h1 : b * r^2/6 - r/3 ≤ B * d := by
      rw [nB, ← n6, ← n3]; exact norm_sub_norm_le _ _
    have h2 : r / 3 ≤ b * r^2 / 12 := by
      have : 1 ≤ b := by
        rw [hb, Real.le_log_iff_exp_le (by norm_num)]
        exact Real.exp_one_lt_d9.le.trans (by norm_num)
      nlinarith
    rw [← mul_div_assoc, le_div_iff₀ b0]; nlinarith
  have db : d / b ≤ 1 := by rw [div_le_one b0]; linarith
  have B_lo' : r^2 / 12 ≤ B :=
    B_lo.trans (mul_le_of_le_one_right (Real.exp_pos _).le db)
  have A_up : A ≤ m * r^2 := by
    have : A ≤ B + r^2/6 := by
      have h := congrArg (fun w : ℂ => ‖w‖) eA
      simp only [norm_exp_log] at h
      rw [← hA] at h
      rw [h, ← n62, hB, ← norm_exp_log z a]
      exact norm_sub_le _ _
    rw [hm]; nlinarith
  have A_lo : r^2 / 12 ≤ A := by
    have h1 : r^2/6 - B ≤ A := by
      have h : z^2/6 = Complex.exp (z * a) - Complex.exp (z * b) := by rw [eA]; ring
      have := congrArg (fun w : ℂ => ‖w‖) h
      simp only [n62] at this
      have t := norm_sub_le (Complex.exp (z * a)) (Complex.exp (z * b))
      rw [← this, norm_exp_log, norm_exp_log, ← hA, ← hB] at t
      linarith
    have h2 : B ≤ r^2 / 12 ∨ r^2/12 < B := le_or_gt _ _
    rcases h2 with h2 | h2
    · linarith
    · have : B ≤ A := by
        rw [hA, hB]
        apply Real.exp_le_exp.mpr
        have hx : 0 ≤ z.re := by
          by_contra hx
          push Not at hx
          have h1 : B ≤ 1 := by
            rw [hB]; exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hx.le a0.le)
          have h3 : (16:ℝ) ≤ r^2 := by nlinarith
          linarith
        exact mul_le_mul_of_nonneg_left ab.le hx
      linarith
  have lr : Real.log (r^2) = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  have l12 : Real.log (r^2/12) = 2 * Real.log r - Real.log 12 := by
    rw [Real.log_div (by positivity) (by norm_num), lr]
  have lm : ∀ c : ℝ, 0 < c → Real.log (c * r^2) = Real.log c + 2 * Real.log r := by
    intro c hc
    rw [Real.log_mul hc.ne' (by positivity), lr]
  have m0 : 0 < m := by positivity
  have q : (0:ℝ) < r^2/12 := by positivity
  have b1 := Real.log_le_log q B_lo'
  have b2 := Real.log_le_log (Real.exp_pos _) B_up
  have a1 := Real.log_le_log q A_lo
  have a2 := Real.log_le_log (Real.exp_pos _) A_up
  rw [hB, Real.log_exp, l12] at b1
  rw [Real.log_exp, lm M M0] at b2
  rw [hA, Real.log_exp, l12] at a1
  rw [Real.log_exp, lm m m0] at a2
  have xK : |z.re| ≤ K := by
    have p3 : z.re * d ≤ Real.log m + Real.log 12 := by rw [hd]; linarith
    have p4 : -(z.re * d) ≤ Real.log M + Real.log 12 := by rw [hd]; linarith
    rw [hK, le_div_iff₀ d0]
    have q1 := le_abs_self (Real.log m)
    have q2 := le_abs_self (Real.log M)
    have q3 := le_abs_self (Real.log 12)
    have q4 := abs_nonneg (Real.log m)
    have q5 := abs_nonneg (Real.log M)
    have : |z.re| * d = |z.re * d| := by rw [abs_mul, abs_of_pos d0]
    rw [this, abs_le]
    constructor <;> linarith
  have hfin : Real.log r ≤ (a * K + Real.log 12) / 2 := by
    have : z.re * a ≤ K * a := mul_le_mul_of_nonneg_right ((le_abs_self _).trans xK) a0.le
    linarith
  have := (Real.log_le_iff_le_exp r0).mp hfin
  linarith

set_option maxHeartbeats 1000000 in
lemma no_finite_zeros : ¬ {z : ℂ | f z = 0}.Finite := by
  intro hZ
  have hm : MeromorphicOn f univ := f_an.meromorphicOn
  have hsupp : (MeromorphicOn.divisor f univ).support.Finite := by
    refine hZ.subset fun u hu => ?_
    by_contra h
    apply hu
    rw [MeromorphicOn.divisor_apply hm (mem_univ u), (f_an u (mem_univ u)).meromorphicOrderAt_eq,
      (f_an u (mem_univ u)).analyticOrderAt_eq_zero.mpr h]
    rfl
  have hnn : ∀ u, 0 ≤ MeromorphicOn.divisor f univ u := by
    intro u
    rw [MeromorphicOn.divisor_apply hm (mem_univ u), (f_an u (mem_univ u)).meromorphicOrderAt_eq]
    cases analyticOrderAt f u <;> simp
  have hord : ∀ u : (univ : Set ℂ), meromorphicOrderAt f u ≠ ⊤ := by
    intro u h
    rw [(f_an u.1 u.2).meromorphicOrderAt_eq] at h
    exact f_order_ne_top u.1 (ENat.map_eq_top_iff.mp h)
  obtain ⟨g, hg, hg0, heq⟩ := hm.extract_zeros_poles hord hsupp
  set D := MeromorphicOn.divisor f univ with hD
  set T := hsupp.toFinset with hT
  set P : ℂ → ℂ := fun x => ∏ u ∈ T, (x - u) ^ (D u).toNat with hP
  have hprod : (∏ᶠ u, (fun x : ℂ => x - u) ^ D u) = P := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := T)]
    · funext x
      rw [Finset.prod_apply, hP]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Pi.pow_apply, ← zpow_natCast, Int.toNat_of_nonneg (hnn u)]
    · intro u hu
      rw [hT, Set.Finite.coe_toFinset]
      intro h
      apply hu
      show (fun x : ℂ => x - u) ^ D u = 1
      rw [h, zpow_zero]
  rw [hprod] at heq
  have hPd : Differentiable ℂ P := by rw [hP]; fun_prop
  have hgd : Differentiable ℂ g := fun z => (hg z (mem_univ z)).differentiableAt
  have hfg : ∀ z, f z = P z * g z := by
    have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp heq 0 (mem_univ _)
    simp only [compl_univ, union_empty] at h1
    have hPg : AnalyticOnNhd ℂ (fun z => P z * g z) univ := fun z _ =>
      (hPd.mul hgd).analyticAt z
    have := f_an.eqOn_of_preconnected_of_frequently_eq hPg isPreconnected_univ
      (mem_univ 0) (Filter.Eventually.frequently h1)
    exact fun z => this (mem_univ z)
  have hg0' : ∀ z, g z ≠ 0 := fun z => hg0 ⟨z, mem_univ z⟩
  have hgd' : Differentiable ℂ (deriv g) := fun z => ((hg z (mem_univ z)).deriv).differentiableAt
  obtain ⟨H, hH⟩ := (hgd'.div hgd hg0').isExactOn_univ
  set G : ℂ → ℂ := fun z => H z - H 0 + Complex.log (g 0) with hG
  have hGd : ∀ z, HasDerivAt G (deriv g z / g z) z := fun z =>
    ((hH z (mem_univ z)).sub_const (H 0)).add_const _
  have hGdiff : Differentiable ℂ G := fun z => (hGd z).differentiableAt
  have hgexp : ∀ z, g z = Complex.exp (G z) := by
    have hq : ∀ z, HasDerivAt (fun w => g w * Complex.exp (-G w)) 0 z := by
      intro z
      refine ((hgd z).hasDerivAt.mul ((hGd z).neg.cexp)).congr_deriv ?_
      simp only [Pi.neg_apply]
      field_simp [hg0' z]
      ring
    intro z
    have := is_const_of_deriv_eq_zero (fun w => (hq w).differentiableAt)
      (fun w => (hq w).deriv) z 0
    have e0 : G 0 = Complex.log (g 0) := by simp [hG]
    rw [e0, Complex.exp_neg, Complex.exp_neg, Complex.exp_log (hg0' 0),
      mul_inv_cancel₀ (hg0' 0)] at this
    have h2 := congrArg (fun w => w * Complex.exp (G z)) this
    simpa [mul_assoc, Complex.exp_ne_zero] using h2
  obtain ⟨R1, hR1, hTR⟩ : ∃ R1 : ℝ, 1 ≤ R1 ∧ ∀ u ∈ T, ‖u‖ + 1 ≤ R1 := by
    refine ⟨1 + ∑ u ∈ T, (‖u‖ + 1), ?_, fun u hu => ?_⟩
    · have : 0 ≤ ∑ u ∈ T, (‖u‖ + 1) := Finset.sum_nonneg fun u _ => by positivity
      linarith
    · have := Finset.single_le_sum (f := fun u : ℂ => ‖u‖ + 1) (fun u _ => by positivity) hu
      linarith
  have hPlow : ∀ z : ℂ, R1 ≤ ‖z‖ → 1 ≤ ‖P z‖ := by
    intro z hz
    rw [hP]; simp only [norm_prod, norm_pow]
    refine Finset.one_le_prod fun u hu => one_le_pow₀ ?_
    have := norm_sub_norm_le z u
    have := hTR u hu
    linarith
  have a0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ab : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have b2 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (1:ℝ)
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith
  have fup : ∀ z : ℂ, ‖f z‖ ≤ 3 * Real.exp (2 * ‖z‖) := by
    intro z
    have hn := norm_nonneg z
    have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
    have t : ∀ c : ℝ, 0 ≤ c → c ≤ 2 → ‖Complex.exp (z * c)‖ ≤ Real.exp (2 * ‖z‖) := by
      intro c c0 c2
      rw [norm_exp_log]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hre c0, mul_le_mul_of_nonneg_left c2 hn]
    have q : ‖z^2/6‖ ≤ Real.exp (2 * ‖z‖) := by
      have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : (0:ℝ) ≤ 2 * ‖z‖)
      have e : ‖z^2/6‖ = ‖z‖^2/6 := by simp
      rw [e]; nlinarith
    have h1 := t _ (a0.trans ab).le b2
    have h2 := t _ a0.le (ab.le.trans b2)
    have h3 := norm_add_le (Complex.exp (z * Real.log 3) - Complex.exp (z * Real.log 2)) (z^2/6)
    have h4 := norm_sub_le (Complex.exp (z * Real.log 3)) (Complex.exp (z * Real.log 2))
    unfold f; linarith
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, (G z).re ≤ C + 2 * ‖z‖ := by
    have hc : Continuous fun z => (G z).re := Complex.continuous_re.comp hGdiff.continuous
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) R1).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M 0 + Real.log 3, ?_, fun z => ?_⟩
    · have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
      have := le_max_right M 0
      linarith
    have l3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
    have hn := norm_nonneg z
    rcases le_total ‖z‖ R1 with h | h
    · have := hM z (by simpa using h)
      have := le_abs_self (G z).re
      rw [Real.norm_eq_abs] at *
      have := le_max_left M 0
      linarith
    · have h1 : Real.exp (G z).re ≤ 3 * Real.exp (2 * ‖z‖) := by
        rw [← Complex.norm_exp, ← hgexp]
        refine le_trans ?_ (fup z)
        rw [hfg, norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) (hPlow z h)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h2
      have := le_max_right M 0
      linarith
  set α := 2 * (C + ‖G 0‖ + 1 + |(G 0).re|) + ‖G 0‖ with hα
  have α0 : 0 ≤ α := by positivity
  have Gup : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖G z‖ ≤ α + 8 * ‖z‖ := by
    intro z hz
    set t := ‖z‖ with ht
    set M := C + 4 * t + |(G 0).re| + 1 with hM
    have M0 : 0 < M := by positivity
    have hb := Complex.borelCaratheodory_zero (f := fun w => G w - G 0) (M := M) (R := 2 * t)
      (z := z) M0 (hGdiff.sub_const _).differentiableOn (by
        intro w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        have h1 := hC w
        have h2 := neg_le_abs (G 0).re
        show (G w - G 0).re ≤ M
        rw [Complex.sub_re]; linarith) (by linarith)
      (by rw [Metric.mem_ball, dist_zero_right]; linarith) (by simp)
    rw [← ht] at hb
    have e : 2 * M * t / (2 * t - t) = 2 * M := by
      have t0 : t ≠ 0 := by positivity
      rw [show 2 * t - t = t by ring]; field_simp
    rw [e] at hb
    have := norm_le_norm_sub_add (G z) (G 0)
    have := norm_nonneg (G 0)
    rw [hα]; linarith
  have dG : ∀ c : ℂ, ‖deriv G c‖ ≤ 17 := by
    intro c
    set R := ‖c‖ + 1 + α with hR
    have hn := norm_nonneg c
    have R0 : 0 < R := by positivity
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := c) (R := R) (C := 17 * R)
      (f := G) R0 hGdiff.diffContOnCl (by
        intro w hw
        rw [mem_sphere_iff_norm] at hw
        have h1 : R - ‖c‖ ≤ ‖w‖ := by
          have := norm_sub_le w c
          linarith
        have h2 : ‖w‖ ≤ R + ‖c‖ := by
          have := norm_le_norm_sub_add w c
          linarith
        have := Gup w (by linarith)
        linarith)
    rwa [mul_div_assoc, div_self R0.ne', mul_one] at this
  have dGd : Differentiable ℂ (deriv G) := fun z => ((hGdiff.analyticAt z).deriv).differentiableAt
  obtain ⟨k, hk⟩ := dGd.exists_const_forall_eq_of_bounded (by
    rw [isBounded_iff_forall_norm_le]
    exact ⟨17, by rintro _ ⟨c, rfl⟩; exact dG c⟩)
  have Glin : ∀ z, G z = k * z + G 0 := by
    have hq : ∀ z, HasDerivAt (fun w => G w - k * w) 0 z := by
      intro z
      have h1 := (hGdiff z).hasDerivAt.sub ((hasDerivAt_id z).const_mul k)
      refine h1.congr_deriv ?_
      rw [hk z]; ring
    intro z
    have := is_const_of_deriv_eq_zero (fun w => (hq w).differentiableAt)
      (fun w => (hq w).deriv) z 0
    simp only [mul_zero, sub_zero] at this
    linear_combination this
  set N := ∑ u ∈ T, (D u).toNat with hN
  have Pup : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, |y| = x → ‖P y‖ ≤ (x + R1) ^ N := by
    intro x hx y hy
    rw [hP, hN]; simp only [norm_prod, norm_pow]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun u _ => by positivity) fun u hu => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have := norm_sub_le (y:ℂ) u
    rw [Complex.norm_real, Real.norm_eq_abs, hy] at this
    have := hTR u hu
    linarith
  have fnorm : ∀ y : ℝ, ‖f y‖ = ‖P y‖ * Real.exp (k.re * y + (G 0).re) := by
    intro y
    rw [hfg, norm_mul, hgexp, Complex.norm_exp, Glin]
    congr 2
    simp
  have decay : ∀ c : ℝ, 0 < c → Tendsto (fun x : ℝ => (x + R1) ^ N * Real.exp (-(c * x)))
      atTop (𝓝 0) := by
    intro c hc
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N:ℝ) c hc
    have h2 := (h.comp (tendsto_atTop_add_const_right atTop R1 tendsto_id)).const_mul
      (Real.exp (c * R1))
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, id, Real.rpow_natCast]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have freal : ∀ y : ℝ, |Real.exp (y * Real.log 3) - Real.exp (y * Real.log 2) + y^2/6| = ‖f y‖ := by
    intro y
    rw [f_real, Complex.norm_real, Real.norm_eq_abs,
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3),
      Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm y, mul_comm y]
  rcases le_or_gt k.re 0 with hk0 | hk0
  · set d := Real.log 3 - Real.log 2 with hd
    have d0 : 0 < d := by linarith
    have L : Tendsto (fun x : ℝ => 1 - Real.exp (-(d * x))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop d0))
    have U := (decay (Real.log 3) (a0.trans ab)).mul_const (Real.exp (G 0).re)
    rw [zero_mul] at U
    have := le_of_tendsto_of_tendsto L U (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      have h1 : Real.exp (x * Real.log 3) * (1 - Real.exp (-(d * x))) ≤ ‖f x‖ := by
        rw [← freal]
        refine le_trans ?_ (le_abs_self _)
        rw [mul_sub, mul_one, ← Real.exp_add]
        have e : x * Real.log 3 + -(d * x) = x * Real.log 2 := by rw [hd]; ring
        rw [e]
        have := sq_nonneg x
        linarith
      have h2 : ‖f x‖ ≤ (x + R1)^N * Real.exp (G 0).re := by
        rw [fnorm]
        refine mul_le_mul (Pup x hx x (abs_of_nonneg hx)) (Real.exp_le_exp.mpr ?_)
          (Real.exp_pos _).le (by have : 0 ≤ x + R1 := (by linarith); positivity)
        have := mul_nonpos_of_nonpos_of_nonneg hk0 hx
        linarith
      have h3 := h1.trans h2
      have e : Real.exp (-(Real.log 3 * x)) * Real.exp (x * Real.log 3) = 1 := by
        rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(Real.log 3 * x))).le
      rw [← mul_assoc, e, one_mul] at h4
      refine h4.trans (le_of_eq ?_)
      ring)
    norm_num at this
  · have U := (decay k.re hk0).mul_const (Real.exp (G 0).re)
    rw [zero_mul] at U
    have h1 := U.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
    obtain ⟨x, hx1, hx2⟩ := (h1.and (eventually_ge_atTop (12:ℝ))).exists
    have hx : 0 ≤ x := by linarith
    have h2 : ‖f ((-x : ℝ))‖ ≤ (x + R1)^N * Real.exp (-(k.re * x)) * Real.exp (G 0).re := by
      rw [fnorm, mul_assoc, ← Real.exp_add]
      refine mul_le_mul (Pup x hx (-x) (by rw [abs_neg, abs_of_nonneg hx]))
        (Real.exp_le_exp.mpr (le_of_eq (by ring))) (Real.exp_pos _).le
        (by have : 0 ≤ x + R1 := (by linarith); positivity)
    have h3 : 1 ≤ ‖f ((-x : ℝ))‖ := by
      rw [← freal]
      refine le_trans ?_ (le_abs_self _)
      have p1 := Real.exp_pos (-x * Real.log 3)
      have p2 : Real.exp (-x * Real.log 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_326523.main := by
  have hfin : {z : ℂ | f z = 0 ∧ deriv f z = 0}.Finite := by
    obtain ⟨R, hR⟩ := mult_bounded
    refine (finite_zeros_bounded R).subset fun z hz => ?_
    exact ⟨by simpa using hR z hz.1 hz.2, hz.1⟩
  refine ⟨f_real, fun h => no_finite_zeros ((h.union hfin).subset fun z hz => ?_), hfin⟩
  by_cases hd : deriv f z = 0
  · exact Or.inr ⟨hz, hd⟩
  · exact Or.inl ⟨hz, hd⟩
