import OMAStatements.S_mo_504689

namespace OMA.S_mo_504689

open Complex

/-! ### Part 1: `irrationalElements C(Circle, ℂ)` is disconnected -/

private lemma mem_slitPlane_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ slitPlane := by
  left
  have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
    simpa [sub_re, one_re] using Complex.abs_re_le_norm (w - 1)
  linarith [(abs_lt.1 (h1.trans_lt hw)).1]

private lemma ne_zero_of_norm_sub_one_lt_one {w : ℂ} (hw : ‖w - 1‖ < 1) : w ≠ 0 := by
  intro h
  rw [h, zero_sub, norm_neg, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma isUnit_of_ne_zero_continuousMap (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) :
    IsUnit f := by
  let g : C(Circle, ℂ) := ⟨fun z ↦ (f z)⁻¹, f.continuous.inv₀ hf⟩
  exact isUnit_iff_exists_inv.2 ⟨g, by ext z; exact mul_inv_cancel₀ (hf z)⟩

private lemma exists_min_norm_pos (f : C(Circle, ℂ)) (hf : ∀ z, f z ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Circle, δ ≤ ‖f z‖ := by
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_norm.comp f.continuous).continuousOn
  refine ⟨‖f z₀‖, norm_pos_iff.2 (hf z₀), fun z ↦ hz₀ (Set.mem_univ z)⟩

private def hasContinuousLog : Set C(Circle, ℂ) :=
  {f | ∃ g : C(Circle, ℂ), ∀ z, Complex.exp (g z) = f z}

private lemma hasContinuousLog_of_close {f h : C(Circle, ℂ)}
    (hf : f ∈ hasContinuousLog) (hfh : ∀ z, ‖h z - f z‖ < ‖f z‖) :
    h ∈ hasContinuousLog := by
  obtain ⟨g, hg⟩ := hf
  have hne : ∀ z, f z ≠ 0 := fun z ↦ by rw [← hg z]; exact Complex.exp_ne_zero _
  have hratio : ∀ z, ‖h z / f z - 1‖ < 1 := fun z ↦ by
    have hpos : 0 < ‖f z‖ := norm_pos_iff.2 (hne z)
    rw [div_sub_one (hne z), norm_div, div_lt_one hpos]
    exact hfh z
  have hcont_ratio : Continuous (fun z : Circle ↦ h z / f z) :=
    h.continuous.div f.continuous hne
  have hcont_log : Continuous (fun z : Circle ↦ Complex.log (h z / f z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp (g := Complex.log) (f := fun z : Circle ↦ h z / f z) (x := z)
      (continuousAt_clog (mem_slitPlane_of_norm_sub_one_lt_one (hratio z)))
      hcont_ratio.continuousAt
  refine ⟨⟨fun z ↦ g z + Complex.log (h z / f z), g.continuous.add hcont_log⟩, fun z ↦ ?_⟩
  simp only [ContinuousMap.coe_mk, Complex.exp_add, hg z,
    Complex.exp_log (ne_zero_of_norm_sub_one_lt_one (hratio z))]
  exact mul_div_cancel₀ (h z) (hne z)

private lemma isOpen_hasContinuousLog_inter :
    IsOpen (hasContinuousLog ∩ {f : C(Circle, ℂ) | ∀ z, f z ≠ 0}) := by
  rw [Metric.isOpen_iff]
  rintro f ⟨hflog, hfne⟩
  obtain ⟨δ, hδ, hmin⟩ := exists_min_norm_pos f hfne
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  have hclose : ∀ z, ‖h z - f z‖ < ‖f z‖ := fun z ↦ by
    have hle : ‖h z - f z‖ ≤ dist h f := by
      simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (h - f) z
    exact hle.trans_lt (hh.trans_le (hmin z))
  refine ⟨hasContinuousLog_of_close hflog hclose, fun z hz ↦ ?_⟩
  have := hclose z
  rw [hz, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

private lemma isOpen_compl_hasContinuousLog_inter :
    IsOpen (hasContinuousLogᶜ ∩ {f : C(Circle, ℂ) | ∀ z, f z ≠ 0}) := by
  rw [Metric.isOpen_iff]
  rintro f ⟨hfnot, hfne⟩
  obtain ⟨δ, hδ, hmin⟩ := exists_min_norm_pos f hfne
  refine ⟨δ / 2, half_pos hδ, fun h hh ↦ ?_⟩
  have hclose : ∀ z, ‖f z - h z‖ < ‖h z‖ := fun z ↦ by
    have hle : ‖h z - f z‖ ≤ dist h f := by
      simpa [dist_eq_norm] using ContinuousMap.norm_coe_le_norm (h - f) z
    have hlt : ‖h z - f z‖ < δ / 2 := hle.trans_lt hh
    have hfz : δ ≤ ‖f z‖ := hmin z
    have hhz : ‖f z‖ - ‖h z - f z‖ ≤ ‖h z‖ := by
      have := norm_sub_norm_le (f z) (h z)
      rw [norm_sub_rev] at this
      linarith
    rw [norm_sub_rev]
    linarith
  refine ⟨fun hhlog ↦ hfnot (hasContinuousLog_of_close hhlog hclose), fun z hz ↦ ?_⟩
  have := hclose z
  rw [hz, sub_zero, norm_zero] at this
  exact (norm_nonneg (f z)).not_gt this

private lemma irrationalElements_subset_ne_zero :
    irrationalElements C(Circle, ℂ) ⊆ {f : C(Circle, ℂ) | ∀ z, f z ≠ 0} := by
  intro f hf z hz
  have h0 : ((0 : ℚ) : ℂ) ∉ spectrum ℂ f := hf 0
  rw [spectrum.mem_iff, not_not] at h0
  simp only [Rat.cast_zero, map_zero, zero_sub] at h0
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 h0
  have h1 := ContinuousMap.congr_fun hg z
  simp [hz] at h1

private lemma circle_disconnected : ¬ IsConnected (irrationalElements C(Circle, ℂ)) := by
  intro hconn
  let U := hasContinuousLog ∩ {f : C(Circle, ℂ) | ∀ z, f z ≠ 0}
  let V := hasContinuousLogᶜ ∩ {f : C(Circle, ℂ) | ∀ z, f z ≠ 0}
  let f₀ : C(Circle, ℂ) := ContinuousMap.const Circle Complex.I
  let f₁ : C(Circle, ℂ) :=
    ⟨fun z : Circle ↦ ((Real.sqrt 2 : ℂ)⁻¹) * (z : ℂ),
      continuous_const.mul continuous_subtype_val⟩
  have hf₀_irr : f₀ ∈ irrationalElements C(Circle, ℂ) := by
    intro q hq
    rw [spectrum.mem_iff] at hq
    apply hq
    refine isUnit_of_ne_zero_continuousMap _ fun z h ↦ ?_
    have him := congrArg Complex.im h
    simp [f₀] at him
  have hf₀_U : f₀ ∈ U := by
    refine ⟨⟨ContinuousMap.const Circle (Real.pi / 2 * Complex.I), fun z ↦ ?_⟩, fun z ↦ by
      simp [f₀]⟩
    simp [f₀, Complex.exp_pi_div_two_mul_I]
  have hf₁_irr : f₁ ∈ irrationalElements C(Circle, ℂ) := by
    intro q hq
    rw [spectrum.mem_iff] at hq
    apply hq
    refine isUnit_of_ne_zero_continuousMap _ fun z h ↦ ?_
    have heq : (q : ℂ) = ((Real.sqrt 2 : ℂ)⁻¹) * (z : ℂ) := by
      have : (q : ℂ) - ((Real.sqrt 2 : ℂ)⁻¹) * (z : ℂ) = 0 := by simpa [f₁] using h
      exact sub_eq_zero.1 this
    have hnorm := congrArg norm heq
    simp only [Complex.norm_ratCast, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, Circle.norm_coe, mul_one, abs_of_nonneg (Real.sqrt_nonneg 2)] at hnorm
    have hrt2 : Real.sqrt 2 = |(q : ℝ)|⁻¹ := by rw [hnorm, inv_inv]
    exact irrational_sqrt_two ⟨(|q|)⁻¹, by push_cast; exact hrt2.symm⟩
  have hf₁_V : f₁ ∈ V := by
    refine ⟨fun hf₁_log ↦ ?_, fun z h ↦ ?_⟩
    · obtain ⟨g, hg⟩ := hf₁_log
      let φ : ℝ → ℂ := fun t ↦
        g (Circle.exp t) - ((Real.log ((Real.sqrt 2)⁻¹) : ℝ) : ℂ) - (t : ℂ) * Complex.I
      have hφ_cont : Continuous φ :=
        (g.continuous.comp Circle.exp.continuous).sub continuous_const |>.sub
          (Complex.continuous_ofReal.mul continuous_const)
      have hφ_exp : ∀ t : ℝ, Complex.exp (φ t) = 1 := fun t ↦ by
        simp only [φ, Complex.exp_sub, hg (Circle.exp t), f₁, ContinuousMap.coe_mk]
        have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by norm_num))
        rw [← Complex.ofReal_exp, Real.exp_log hpos, Circle.coe_exp]
        push_cast
        have h1 : (Real.sqrt 2 : ℂ) ≠ 0 := by
          simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
        have h2 : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        field_simp [h1, h2]
      have hφ_int : ∀ t : ℝ, ∃ n : ℤ, φ t = n * (2 * Real.pi * Complex.I) :=
        fun t ↦ Complex.exp_eq_one_iff.1 (hφ_exp t)
      have hφ_loc : IsLocallyConstant φ := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro t₀
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hmem : Metric.ball (φ t₀) (2 * Real.pi) ∈ nhds (φ t₀) :=
          Metric.ball_mem_nhds _ h2pi
        filter_upwards [hφ_cont.continuousAt hmem] with t ht
        obtain ⟨n, hn⟩ := hφ_int t
        obtain ⟨n₀, hn₀⟩ := hφ_int t₀
        rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, hn, hn₀, ← sub_mul, norm_mul,
          show ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi by
            simp [abs_of_pos Real.pi_pos]] at ht
        have hnorm_int : ‖((n - n₀ : ℤ) : ℂ)‖ < 1 := by
          have : ‖((n : ℂ) - (n₀ : ℂ))‖ * (2 * Real.pi) < 1 * (2 * Real.pi) := by
            simpa [one_mul] using ht
          simpa using lt_of_mul_lt_mul_right this h2pi.le
        rw [Complex.norm_intCast] at hnorm_int
        have hdiff : |(n - n₀ : ℝ)| < 1 := by exact_mod_cast hnorm_int
        have hzeq : n - n₀ = 0 := by
          have h1 : (-1 : ℤ) < n - n₀ := by exact_mod_cast (abs_lt.1 hdiff).1
          have h2 : n - n₀ < 1 := by exact_mod_cast (abs_lt.1 hdiff).2
          omega
        have hne : n = n₀ := sub_eq_zero.1 hzeq
        rw [hn, hn₀, hne]
      have hconst : φ (2 * Real.pi) = φ 0 :=
        (congr_fun (hφ_loc.eq_const (2 * Real.pi)) 0).symm
      have hexp2pi : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
        ext
        simp
      simp only [φ, hexp2pi, Complex.ofReal_zero, zero_mul, sub_zero] at hconst
      have hzero : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by
        have := sub_eq_zero.2 hconst
        linear_combination -this
      have him := congrArg Complex.im hzero
      simp [Real.pi_ne_zero] at him
    · have h1 : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
        simp [Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
      have h2 : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
      simp only [f₁, ContinuousMap.coe_mk] at h
      exact mul_ne_zero h1 h2 h
  have hsub : irrationalElements C(Circle, ℂ) ⊆ U ∪ V := by
    intro f hf
    have hne := irrationalElements_subset_ne_zero hf
    by_cases hlog : f ∈ hasContinuousLog
    · exact Or.inl ⟨hlog, hne⟩
    · exact Or.inr ⟨hlog, hne⟩
  obtain ⟨f, _, ⟨hfU, _⟩, ⟨hfV, _⟩⟩ := hconn.2 U V
    isOpen_hasContinuousLog_inter isOpen_compl_hasContinuousLog_inter
    hsub ⟨f₀, hf₀_irr, hf₀_U⟩ ⟨f₁, hf₁_irr, hf₁_V⟩
  exact hfV hfU

/-! ### Part 2: `irrationalElements (Matrix (Fin 2) (Fin 2) ℂ)` is connected -/

private lemma joinedIn_irrational_C_seg {z w : ℂ}
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ q : ℚ, (1 - (t : ℂ)) * z + (t : ℂ) * w ≠ (q : ℂ)) :
    JoinedIn {u : ℂ | ∀ q : ℚ, u ≠ (q : ℂ)} z w := by
  refine ⟨⟨⟨fun t : unitInterval ↦ (1 - ((t : ℝ) : ℂ)) * z + ((t : ℝ) : ℂ) * w, by
    fun_prop⟩, by simp, by simp⟩, fun t q ↦ hseg t t.2.1 t.2.2 q⟩

private lemma joinedIn_irrational_C (z : ℂ) (hz : ∀ q : ℚ, z ≠ (q : ℂ)) :
    JoinedIn {u : ℂ | ∀ q : ℚ, u ≠ (q : ℂ)} z Complex.I := by
  by_cases hre : ∀ q : ℚ, z.re ≠ (q : ℝ)
  · have h1 : JoinedIn {u : ℂ | ∀ q : ℚ, u ≠ (q : ℂ)} z (z.re + Complex.I) := by
      refine joinedIn_irrational_C_seg fun t _ _ q h ↦ hre q ?_
      have := congrArg Complex.re h
      simp only [add_re, mul_re, sub_re, one_re, ofReal_re, ofReal_im, sub_im, one_im,
        sub_zero, sub_self, I_re, zero_mul, add_zero, ratCast_re] at this
      linarith
    have h2 : JoinedIn {u : ℂ | ∀ q : ℚ, u ≠ (q : ℂ)} (z.re + Complex.I) Complex.I := by
      refine joinedIn_irrational_C_seg fun t _ _ q h ↦ ?_
      have := congrArg Complex.im h
      simp only [add_im, mul_im, sub_re, one_re, ofReal_re, ofReal_im, sub_im, one_im,
        mul_zero, sub_self, I_re, I_im, zero_mul, add_zero, mul_one, ratCast_im] at this
      linarith
    exact h1.trans h2
  · push Not at hre
    obtain ⟨q₀, hq₀⟩ := hre
    have him : z.im ≠ 0 := by
      intro h0
      apply hz q₀
      apply Complex.ext
      · simp [hq₀]
      · simp [h0]
    have hrt2 : ∀ q : ℚ, Real.sqrt 2 ≠ (q : ℝ) := fun q h ↦ irrational_sqrt_two ⟨q, h.symm⟩
    have h1 : JoinedIn {u : ℂ | ∀ q : ℚ, u ≠ (q : ℂ)} z
        ((Real.sqrt 2 : ℂ) + (z.im : ℂ) * Complex.I) := by
      refine joinedIn_irrational_C_seg fun t _ _ q h ↦ him ?_
      have := congrArg Complex.im h
      simp only [add_im, mul_im, sub_re, one_re, ofReal_re, ofReal_im, sub_im, one_im,
        mul_zero, sub_self, I_re, I_im, zero_mul, add_zero, mul_one, ratCast_im] at this
      linarith
    have h2 : JoinedIn {u : ℂ | ∀ q : ℚ, u ≠ (q : ℂ)}
        ((Real.sqrt 2 : ℂ) + (z.im : ℂ) * Complex.I) ((Real.sqrt 2 : ℂ) + Complex.I) := by
      refine joinedIn_irrational_C_seg fun t _ _ q h ↦ hrt2 q ?_
      have := congrArg Complex.re h
      simp only [add_re, mul_re, sub_re, one_re, ofReal_re, ofReal_im, sub_im, one_im,
        sub_zero, mul_zero, sub_self, I_re, I_im, zero_mul, add_zero, mul_one,
        ratCast_re] at this
      linarith
    have h3 : JoinedIn {u : ℂ | ∀ q : ℚ, u ≠ (q : ℂ)}
        ((Real.sqrt 2 : ℂ) + Complex.I) Complex.I := by
      refine joinedIn_irrational_C_seg fun t _ _ q h ↦ ?_
      have := congrArg Complex.im h
      simp only [add_im, mul_im, sub_re, one_re, ofReal_re, ofReal_im, sub_im, one_im,
        mul_zero, sub_self, I_re, I_im, zero_mul, add_zero, mul_one, ratCast_im] at this
      linarith
    exact (h1.trans h2).trans h3

private lemma upper_mem_irrational {μ₁ μ₂ b : ℂ}
    (h1 : ∀ q : ℚ, μ₁ ≠ (q : ℂ)) (h2 : ∀ q : ℚ, μ₂ ≠ (q : ℂ)) :
    (Matrix.of ![![μ₁, b], ![0, μ₂]] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      irrationalElements (Matrix (Fin 2) (Fin 2) ℂ) := by
  intro q hq
  rw [spectrum.mem_iff] at hq
  apply hq
  rw [Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, zero_sub]
  exact mul_ne_zero (sub_ne_zero.2 (h1 q).symm) (sub_ne_zero.2 (h2 q).symm)

private lemma upper_joinedIn_I {μ₁ μ₂ b : ℂ}
    (h1 : ∀ q : ℚ, μ₁ ≠ (q : ℂ)) (h2 : ∀ q : ℚ, μ₂ ≠ (q : ℂ)) :
    JoinedIn (irrationalElements (Matrix (Fin 2) (Fin 2) ℂ))
      (Matrix.of ![![μ₁, b], ![0, μ₂]]) (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hstep1 : JoinedIn (irrationalElements (Matrix (Fin 2) (Fin 2) ℂ))
      (Matrix.of ![![μ₁, b], ![0, μ₂]]) (Matrix.of ![![μ₁, 0], ![0, μ₂]]) := by
    let γ : unitInterval → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ Matrix.of ![![μ₁, (1 - ((t : ℝ) : ℂ)) * b], ![0, μ₂]]
    have hcont : Continuous γ := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> dsimp [γ] <;> fun_prop
    refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩, fun t ↦ upper_mem_irrational h1 h2⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [γ]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [γ]
  obtain ⟨p₁, hp₁⟩ := joinedIn_irrational_C μ₁ h1
  obtain ⟨p₂, hp₂⟩ := joinedIn_irrational_C μ₂ h2
  have hstep2 : JoinedIn (irrationalElements (Matrix (Fin 2) (Fin 2) ℂ))
      (Matrix.of ![![μ₁, 0], ![0, μ₂]]) (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    let γ : unitInterval → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ Matrix.of ![![p₁ t, 0], ![0, p₂ t]]
    have hcont : Continuous γ := by
      refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> dsimp [γ]
      · exact p₁.continuous
      · exact continuous_const
      · exact continuous_const
      · exact p₂.continuous
    refine ⟨⟨⟨γ, hcont⟩, ?_, ?_⟩, fun t ↦ upper_mem_irrational (hp₁ t) (hp₂ t)⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [γ]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [γ]
  exact hstep1.trans hstep2

private lemma mat2_connected : IsConnected (irrationalElements (Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hI_mem : Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈
      irrationalElements (Matrix (Fin 2) (Fin 2) ℂ) := by
    have heq : Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![Complex.I, 0], ![0, Complex.I]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [heq]
    have hI : ∀ q : ℚ, Complex.I ≠ (q : ℂ) := fun q h ↦ by
      have := congrArg Complex.im h
      simp at this
    exact upper_mem_irrational hI hI
  refine IsPathConnected.isConnected ⟨Complex.I • 1, hI_mem, fun A hA ↦ ?_⟩
  suffices h : JoinedIn (irrationalElements (Matrix (Fin 2) (Fin 2) ℂ)) A (Complex.I • 1) from
    h.symm
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  obtain ⟨Δ, hΔ⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * b * c) (by norm_num : 0 < 2)
  let μ₁ := (a + d + Δ) / 2
  let μ₂ := (a + d - Δ) / 2
  have hsum : μ₁ + μ₂ = a + d := by simp only [μ₁, μ₂]; ring
  have hprod : μ₁ * μ₂ = a * d - b * c := by
    have : μ₁ * μ₂ = ((a + d) ^ 2 - Δ ^ 2) / 4 := by simp only [μ₁, μ₂]; ring
    rw [this, hΔ]
    ring
  have hdet : ∀ q : ℂ, (q • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = (q - μ₁) * (q - μ₂) := by
    intro q
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
      zero_sub]
    change (q - a) * (q - d) - -b * -c = (q - μ₁) * (q - μ₂)
    linear_combination q * hsum - hprod
  have hne_eig : ∀ q : ℚ, μ₁ ≠ (q : ℂ) ∧ μ₂ ≠ (q : ℂ) := by
    intro q
    have hunit : IsUnit ((q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) := by
      have hq := hA q
      rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hq
    have hdet_ne : ((q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det ≠ 0 :=
      isUnit_iff_ne_zero.1 (Matrix.isUnit_iff_isUnit_det _ |>.1 hunit)
    rw [hdet] at hdet_ne
    exact ⟨(sub_ne_zero.1 (left_ne_zero_of_mul hdet_ne)).symm,
      (sub_ne_zero.1 (right_ne_zero_of_mul hdet_ne)).symm⟩
  by_cases hc : c = 0
  · have hA_eq : A = Matrix.of ![![a, b], ![0, d]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hc]
    have ha_ne : ∀ q : ℚ, a ≠ (q : ℂ) := fun q haq ↦ by
      have hunit : IsUnit ((q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) := by
        have hq := hA q
        rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hq
      have hdet_ne := isUnit_iff_ne_zero.1 (Matrix.isUnit_iff_isUnit_det _ |>.1 hunit)
      rw [hA_eq, Matrix.det_fin_two] at hdet_ne
      simp [haq] at hdet_ne
    have hd_ne : ∀ q : ℚ, d ≠ (q : ℂ) := fun q hdq ↦ by
      have hunit : IsUnit ((q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) := by
        have hq := hA q
        rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hq
      have hdet_ne := isUnit_iff_ne_zero.1 (Matrix.isUnit_iff_isUnit_det _ |>.1 hunit)
      rw [hA_eq, Matrix.det_fin_two] at hdet_ne
      simp [hdq] at hdet_ne
    rw [hA_eq]
    exact upper_joinedIn_I ha_ne hd_ne
  · let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![μ₁ - d, 1], ![c, 0]]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, c⁻¹], ![1, -((μ₁ - d) * c⁻¹)]]
    have hPQ : P * Q = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, hc]
    have hQP : Q * P = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, hc]
    have hconj : P * Matrix.of ![![μ₁, 1], ![0, μ₂]] * Q = A := by
      have hAP : A * P = P * Matrix.of ![![μ₁, 1], ![0, μ₂]] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [P, c, d, Matrix.mul_apply, Fin.sum_univ_two]
        · linear_combination -μ₁ * hsum + hprod
        · linear_combination -hsum
        · ring
      rw [← hAP, Matrix.mul_assoc, hPQ, Matrix.mul_one]
    obtain ⟨γ, hγ⟩ := upper_joinedIn_I (fun q ↦ (hne_eig q).1) (fun q ↦ (hne_eig q).2) (b := 1)
    let γ' : unitInterval → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ P * γ t * Q
    have hcont : Continuous γ' :=
      (continuous_const.mul γ.continuous).mul continuous_const
    refine ⟨⟨⟨γ', hcont⟩, ?_, ?_⟩, fun t q hq ↦ ?_⟩
    · simp only [γ', γ.source, hconj]
    · simp only [γ', γ.target, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
    · rw [spectrum.mem_iff] at hq
      apply hq
      have hunit : IsUnit ((q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - γ t) := by
        have ht := hγ t q
        rwa [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at ht
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.1 hunit
      refine isUnit_iff_exists_inv.2 ⟨P * u * Q, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      change ((q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P * γ t * Q) * (P * u * Q) = 1
      have hsub : (q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - P * γ t * Q =
          P * ((q : ℂ) • 1 - γ t) * Q := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hPQ]
      rw [hsub]
      calc (P * ((q : ℂ) • 1 - γ t) * Q) * (P * u * Q)
          = P * ((q : ℂ) • 1 - γ t) * (Q * P) * u * Q := by simp [Matrix.mul_assoc]
        _ = P * (((q : ℂ) • 1 - γ t) * u) * Q := by rw [hQP, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = P * 1 * Q := by rw [hu]
        _ = 1 := by rw [Matrix.mul_one, hPQ]

end OMA.S_mo_504689

theorem OMA.solution : type_of% @OMA.S_mo_504689.main :=
  ⟨⟨C(Circle, ℂ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      OMA.S_mo_504689.circle_disconnected⟩,
   OMA.S_mo_504689.mat2_connected⟩
