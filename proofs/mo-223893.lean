import OMAStatements.S_mo_223893

open OMA.S_mo_223893

namespace OMA.Proof_mo_223893

open Complex Filter Topology

/-! ## Spectrum of the twisted Laplacians -/

lemma hasDerivAt_mode (k : ℤ) (t : ℝ) :
    HasDerivAt (mode k) (2 * Real.pi * Complex.I * k * mode k t) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have h2 := (h1.const_mul (2 * Real.pi * Complex.I * k)).cexp
  show HasDerivAt (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * k * t)) _ t
  convert h2 using 1
  simp only [mode]
  ring

lemma deriv_mode (k : ℤ) :
    deriv (mode k) = fun t => 2 * Real.pi * Complex.I * k * mode k t :=
  funext fun t => (hasDerivAt_mode k t).deriv

lemma deriv_const_mul_mode (a : ℂ) (k : ℤ) :
    deriv (fun t => a * mode k t) = fun t => a * (2 * Real.pi * Complex.I * k * mode k t) := by
  funext t
  exact ((hasDerivAt_mode k t).const_mul a).deriv

lemma part1 (c : ℝ) (k : ℤ) :
    dTwAdj c (dTw c (mode k)) = fun t => (eig c k : ℂ) * mode k t := by
  have h : dTw c (mode k) = fun t => (2 * Real.pi * Complex.I * k + c) * mode k t := by
    funext t
    simp only [dTw, deriv_mode]
    ring
  rw [h]
  funext t
  simp only [dTwAdj, deriv_const_mul_mode, eig]
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ) * k) ^ 2 * mode k t) * Complex.I_sq

lemma part2 (c : ℝ) (k : ℤ) :
    dTw c (dTwAdj c (mode k)) = fun t => (eig c k : ℂ) * mode k t := by
  have h : dTwAdj c (mode k) = fun t => (c - 2 * Real.pi * Complex.I * k) * mode k t := by
    funext t
    simp only [dTwAdj, deriv_mode]
    ring
  rw [h]
  funext t
  simp only [dTw, deriv_const_mul_mode, eig]
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ) * k) ^ 2 * mode k t) * Complex.I_sq

/-! ## The domain -/

lemma isOpen_Dom : IsOpen Dom := by
  have hre := Complex.continuous_re
  have him := Complex.continuous_im
  refine (isOpen_lt continuous_const hre).inter ((isOpen_lt hre continuous_const).inter
    ((isOpen_lt continuous_const him).inter ((isOpen_lt him continuous_const).inter
    (isOpen_lt ((continuous_const.mul hre).sub continuous_const) him))))

lemma convex_Dom : Convex ℝ Dom := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3, x4, x5⟩ := hx
  obtain ⟨y1, y2, y3, y4, y5⟩ := hy
  have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hre, him] <;> rcases ha.eq_or_lt with h | h
  · subst h; simp at hab; subst hab; simpa using y1
  · nlinarith [mul_pos h (by linarith : 0 < x.re + 1 / 4), mul_nonneg hb (by linarith : 0 ≤ y.re + 1 / 4)]
  · subst h; simp at hab; subst hab; simpa using y2
  · nlinarith [mul_pos h (by linarith : 0 < 1 - x.re), mul_nonneg hb (by linarith : 0 ≤ 1 - y.re)]
  · subst h; simp at hab; subst hab; simpa using y3
  · nlinarith [mul_pos h (by linarith : 0 < x.im + 1), mul_nonneg hb (by linarith : 0 ≤ y.im + 1)]
  · subst h; simp at hab; subst hab; simpa using y4
  · nlinarith [mul_pos h (by linarith : 0 < 1 - x.im), mul_nonneg hb (by linarith : 0 ≤ 1 - y.im)]
  · subst h; simp at hab; subst hab; simpa using y5
  · nlinarith [mul_pos h (by linarith : 0 < x.im - 2 * x.re + 1),
      mul_nonneg hb (by linarith : 0 ≤ y.im - 2 * y.re + 1)]

lemma zero_mem_Dom : (0 : ℂ) ∈ Dom := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

lemma norm_le_of_mem_Dom {s : ℂ} (hs : s ∈ Dom) : ‖s‖ ≤ 2 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := hs
  have := Complex.norm_le_abs_re_add_abs_im s
  have : |s.re| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have : |s.im| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

lemma two_mul_ne_one_of_mem_Dom {s : ℂ} (hs : s ∈ Dom) : 2 * s ≠ 1 := by
  intro h
  have hr : s.re = 1 / 2 := by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hi : s.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linarith
  obtain ⟨_, _, _, _, h5⟩ := hs
  rw [hr, hi] at h5
  norm_num at h5

/-! ## Exponential form of real powers -/

lemma cpow_eq_exp {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ((r : ℝ) : ℂ) ^ w = Complex.exp (w * (Real.log r : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ← Complex.ofReal_log hr.le,
    mul_comm]

lemma norm_exp_sub_one_le' (w : ℂ) : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  simpa using this


/-! ## The continuation -/

noncomputable def pp (n : ℕ) : ℝ := 2 * Real.pi * (n + 1)

noncomputable def xx (c : ℝ) (n : ℕ) : ℝ := c ^ 2 / pp n ^ 2

noncomputable def gg (c : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-2 * s * (Real.log (pp n) : ℂ)) *
    (Complex.exp (-s * (Real.log (1 + xx c n) : ℂ)) - 1)

noncomputable def FF (c : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log (c ^ 2) : ℂ)) +
    2 * Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)) * riemannZeta (2 * s) +
    2 * ∑' n, gg c n s

noncomputable def uu (c : ℝ) (n : ℕ) : ℝ :=
  2 * Real.exp (2 * c ^ 2) * c ^ 2 * Real.exp (-(3 / 2) * Real.log (n + 1))

lemma pp_pos (n : ℕ) : 0 < pp n := by unfold pp; positivity

lemma le_pp (n : ℕ) : (n : ℝ) + 1 ≤ pp n := by
  unfold pp
  have := Real.pi_gt_three
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

lemma one_le_pp (n : ℕ) : 1 ≤ pp n := by
  have := le_pp n
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

lemma xx_nonneg (c : ℝ) (n : ℕ) : 0 ≤ xx c n := by unfold xx; positivity

lemma xx_le (c : ℝ) (n : ℕ) : xx c n ≤ c ^ 2 :=
  div_le_self (sq_nonneg c) (one_le_pow₀ (one_le_pp n))

lemma gg_bound (c : ℝ) (n : ℕ) {s : ℂ} (hs : s ∈ Dom) : ‖gg c n s‖ ≤ uu c n := by
  have h1 : -1 / 4 < s.re := hs.1
  have hsn := norm_le_of_mem_Dom hs
  unfold gg
  rw [norm_mul]
  have hL : 0 ≤ Real.log (pp n) := Real.log_nonneg (one_le_pp n)
  have hx0 := xx_nonneg c n
  have hL'0 : 0 ≤ Real.log (1 + xx c n) := Real.log_nonneg (by linarith)
  have hL'x : Real.log (1 + xx c n) ≤ xx c n := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + xx c n)
    linarith
  have e1 : ‖Complex.exp (-2 * s * (Real.log (pp n) : ℂ))‖ ≤ Real.exp ((1 / 2) * Real.log (pp n)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    simp
    nlinarith
  have hw : ‖-s * (Real.log (1 + xx c n) : ℂ)‖ ≤ 2 * xx c n := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hL'0]
    nlinarith [norm_nonneg s]
  have e2 : ‖Complex.exp (-s * (Real.log (1 + xx c n) : ℂ)) - 1‖ ≤
      2 * xx c n * Real.exp (2 * c ^ 2) := by
    refine (norm_exp_sub_one_le' _).trans ?_
    exact mul_le_mul hw (Real.exp_le_exp.2 (by linarith [xx_le c n])) (Real.exp_pos _).le
      (by positivity)
  have hp2 : pp n ^ 2 = Real.exp (2 * Real.log (pp n)) := by
    rw [show (2 : ℝ) * Real.log (pp n) = Real.log (pp n) + Real.log (pp n) by ring, Real.exp_add,
      Real.exp_log (pp_pos n)]
    ring
  calc _ ≤ Real.exp ((1 / 2) * Real.log (pp n)) * (2 * xx c n * Real.exp (2 * c ^ 2)) :=
        mul_le_mul e1 e2 (norm_nonneg _) (Real.exp_pos _).le
    _ = 2 * Real.exp (2 * c ^ 2) * c ^ 2 *
          (Real.exp ((1 / 2) * Real.log (pp n)) / pp n ^ 2) := by
        unfold xx; ring
    _ ≤ uu c n := by
        unfold uu
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hp2, ← Real.exp_sub]
        apply Real.exp_le_exp.2
        have : Real.log ((n : ℝ) + 1) ≤ Real.log (pp n) := Real.log_le_log (by positivity) (le_pp n)
        linarith

lemma summable_uu (c : ℝ) : Summable (uu c) := by
  unfold uu
  apply Summable.mul_left
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2))
  refine h.congr (fun n => ?_)
  push_cast
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_neg]
  congr 1
  ring

lemma gg_diff (c : ℝ) (n : ℕ) : Differentiable ℂ (gg c n) := by
  unfold gg
  fun_prop

lemma diffOn_sum (c : ℝ) : DifferentiableOn ℂ (fun s => ∑' n, gg c n s) Dom :=
  Complex.differentiableOn_tsum_of_summable_norm (summable_uu c)
    (fun n => (gg_diff c n).differentiableOn) isOpen_Dom (fun n _ hs => gg_bound c n hs)

lemma diffOn_FF (c : ℝ) : DifferentiableOn ℂ (FF c) Dom := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have hz : DifferentiableAt ℂ (fun s : ℂ => riemannZeta (2 * s)) s :=
    (differentiableAt_riemannZeta (two_mul_ne_one_of_mem_Dom hs)).comp s
      (differentiableAt_id.const_mul (2 : ℂ))
  have hsum : DifferentiableAt ℂ (fun s => ∑' n, gg c n s) s :=
    (diffOn_sum c).differentiableAt (isOpen_Dom.mem_nhds hs)
  have he1 : DifferentiableAt ℂ (fun s : ℂ => Complex.exp (-s * (Real.log (c ^ 2) : ℂ))) s := by
    fun_prop
  have he2 : DifferentiableAt ℂ
      (fun s : ℂ => Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ))) s := by
    fun_prop
  exact (he1.add ((he2.const_mul (2 : ℂ)).mul hz)).add (hsum.const_mul (2 : ℂ))

lemma csq_pos {c : ℝ} (hc : c ≠ 0) : 0 < c ^ 2 :=
  lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))

lemma eig_pos {c : ℝ} (hc : c ≠ 0) (k : ℤ) : 0 < eig c k := by
  unfold eig
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (csq_pos hc)

lemma eig_succ (c : ℝ) (n : ℕ) : eig c ((n : ℤ) + 1) = pp n ^ 2 * (1 + xx c n) := by
  have h : (2 * Real.pi * ((n : ℝ) + 1)) ≠ 0 := by positivity
  unfold eig xx pp
  push_cast
  field_simp

lemma eig_neg (c : ℝ) (k : ℤ) : eig c (-k) = eig c k := by
  unfold eig
  push_cast
  ring

lemma eig_zero (c : ℝ) : eig c 0 = c ^ 2 := by simp [eig]

lemma term_succ {c : ℝ} (hc : c ≠ 0) (n : ℕ) (s : ℂ) :
    ((eig c ((n : ℤ) + 1) : ℝ) : ℂ) ^ (-s) =
      Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)) *
        Complex.exp (-2 * s * (Real.log ((n : ℝ) + 1) : ℂ)) + gg c n s := by
  rw [cpow_eq_exp (eig_pos hc _), eig_succ]
  have hp := pp_pos n
  have hx : 0 < 1 + xx c n := by linarith [xx_nonneg c n]
  have hpp : Real.log (pp n) = Real.log (2 * Real.pi) + Real.log ((n : ℝ) + 1) := by
    unfold pp
    rw [Real.log_mul (by positivity) (by positivity)]
  have key : -s * ((Real.log (pp n ^ 2 * (1 + xx c n)) : ℝ) : ℂ) =
      (-2 * s * (Real.log (2 * Real.pi) : ℂ) + -2 * s * (Real.log ((n : ℝ) + 1) : ℂ)) +
        -s * (Real.log (1 + xx c n) : ℂ) := by
    rw [Real.log_mul (by positivity) hx.ne', Real.log_pow, hpp]
    push_cast
    ring
  rw [key, Complex.exp_add, Complex.exp_add]
  unfold gg
  rw [hpp]
  push_cast
  rw [show -2 * s * ((Real.log (2 * Real.pi) : ℂ) + (Real.log ((n : ℝ) + 1) : ℂ)) =
      -2 * s * (Real.log (2 * Real.pi) : ℂ) + -2 * s * (Real.log ((n : ℝ) + 1) : ℂ) by ring,
    Complex.exp_add]
  ring

lemma zeta_hasSum {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun n : ℕ => Complex.exp (-2 * s * (Real.log ((n : ℝ) + 1) : ℂ)))
      (riemannZeta (2 * s)) := by
  have h2 : 1 < (2 * s).re := by simp; linarith
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 * s)) := by
    have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 h2)
    push_cast at this
    exact this
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2]
  convert hsum.hasSum using 1
  funext n
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    cpow_eq_exp (by positivity), one_div, ← Complex.exp_neg]
  congr 1
  ring

lemma agree {c : ℝ} (hc : c ≠ 0) {s : ℂ} (hs : s ∈ Dom) (hre : 1 / 2 < s.re) :
    FF c s = specZeta c s := by
  have hg : HasSum (fun n => gg c n s) (∑' n, gg c n s) :=
    ((summable_uu c).of_norm_bounded (fun n => gg_bound c n hs)).hasSum
  have h1 : HasSum (fun n : ℕ => ((eig c ((n : ℤ) + 1) : ℝ) : ℂ) ^ (-s))
      (Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)) * riemannZeta (2 * s) +
        ∑' n, gg c n s) := by
    have := ((zeta_hasSum hre).mul_left
      (Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)))).add hg
    simp only [term_succ hc]
    exact this
  have hZ : HasSum (fun k : ℤ => ((eig c k : ℝ) : ℂ) ^ (-s))
      ((((eig c 0 : ℝ) : ℂ) ^ (-s) +
        (Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)) * riemannZeta (2 * s) +
          ∑' n, gg c n s)) +
        (Complex.exp (-2 * s * (Real.log (2 * Real.pi) : ℂ)) * riemannZeta (2 * s) +
          ∑' n, gg c n s)) := by
    apply HasSum.of_nat_of_neg_add_one
    · rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_left]
      exact h1
    · simp only [eig_neg]
      exact h1
  unfold specZeta
  rw [hZ.tsum_eq, eig_zero, cpow_eq_exp (csq_pos hc)]
  unfold FF
  ring

/-! ## Derivative at zero -/

lemma hasDerivAt_e1 (L : ℝ) :
    HasDerivAt (fun s : ℂ => Complex.exp (-s * (L : ℂ))) (-(L : ℂ)) 0 := by
  have := ((hasDerivAt_id (0 : ℂ)).neg.mul_const (L : ℂ)).cexp
  exact this.congr_deriv (by simp)

lemma hasDerivAt_e2 (L : ℝ) :
    HasDerivAt (fun s : ℂ => Complex.exp (-2 * s * (L : ℂ))) (-2 * (L : ℂ)) 0 := by
  have := (((hasDerivAt_id (0 : ℂ)).const_mul (-2 : ℂ)).mul_const (L : ℂ)).cexp
  exact this.congr_deriv (by simp)

lemma deriv_gg (c : ℝ) (n : ℕ) : deriv (gg c n) 0 = -(Real.log (1 + xx c n) : ℂ) := by
  have h := (hasDerivAt_e2 (Real.log (pp n))).mul
    ((hasDerivAt_e1 (Real.log (1 + xx c n))).sub_const 1)
  have h' : HasDerivAt (gg c n) _ 0 := h
  rw [h'.deriv]
  simp

lemma sinh_half_ne {c : ℝ} (hc : c ≠ 0) : Real.sinh (c / 2) ≠ 0 := by
  intro h
  have := Real.sinh_injective (h.trans Real.sinh_zero.symm)
  exact hc (by linarith)

lemma euler {c : ℝ} (hc : c ≠ 0) :
    HasSum (fun n => Real.log (1 + xx c n)) (Real.log (Real.sinh (c / 2) / (c / 2))) := by
  have hq : Real.sinh (c / 2) / (c / 2) ≠ 0 := div_ne_zero (sinh_half_ne hc) (div_ne_zero hc two_ne_zero)
  have hE := Complex.tendsto_euler_sin_prod (((c / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfac : ∀ j : ℕ, (1 - (((c / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) =
      ((1 + xx c j : ℝ) : ℂ) := by
    intro j
    have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [mul_pow, Complex.I_sq]
    unfold xx pp
    push_cast
    field_simp
    ring
  have hlhs : (Real.pi : ℂ) * (((c / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      ((c / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  simp_rw [hfac, hlhs, Complex.sin_mul_I] at hE
  have hci : ((c / 2 : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (div_ne_zero hc two_ne_zero)) Complex.I_ne_zero
  have hE2 := hE.const_mul (((c / 2 : ℝ) : ℂ) * Complex.I)⁻¹
  have hP : Tendsto (fun n => ((∏ j ∈ Finset.range n, (1 + xx c j) : ℝ) : ℂ)) atTop
      (𝓝 (((Real.sinh (c / 2) / (c / 2) : ℝ) : ℂ))) := by
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    convert hE2 using 1
    · funext n
      push_cast
      field_simp
    · rw [Complex.ofReal_div, Complex.ofReal_sinh]
      field_simp
  have hR : Tendsto (fun n => ∏ j ∈ Finset.range n, (1 + xx c j)) atTop
      (𝓝 (Real.sinh (c / 2) / (c / 2))) := by
    have := (Complex.continuous_re.tendsto _).comp hP
    simp only [Function.comp_def, Complex.ofReal_re] at this
    exact this
  have hlog := ((Real.continuousAt_log hq).tendsto).comp hR
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => Real.log_nonneg (by linarith [xx_nonneg c n]))]
  refine hlog.congr (fun n => ?_)
  simp only [Function.comp]
  rw [Real.log_prod]
  intro j _
  linarith [xx_nonneg c j]

lemma deriv_FF0 {c : ℝ} (hc : c ≠ 0) :
    deriv (FF c) 0 = -(Real.log (c ^ 2) : ℂ) +
      2 * (-((Real.log (Real.sinh (c / 2) / (c / 2)) : ℝ) : ℂ)) := by
  have h0 := zero_mem_Dom
  have hd1 := hasDerivAt_e1 (Real.log (c ^ 2))
  have hzeta : HasDerivAt (fun s : ℂ => riemannZeta (2 * s))
      ((-Complex.log (2 * Real.pi) / 2) * 2) 0 := by
    have hz : HasDerivAt riemannZeta (deriv riemannZeta (2 * 0)) (2 * 0) :=
      (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
    have hl : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
    have := hz.comp 0 hl
    rw [mul_zero, deriv_riemannZeta_zero] at this
    exact this
  have hd2 := ((hasDerivAt_e2 (Real.log (2 * Real.pi))).const_mul (2 : ℂ)).mul hzeta
  have hsum : HasDerivAt (fun s => ∑' n, gg c n s) (deriv (fun s => ∑' n, gg c n s) 0) 0 :=
    ((diffOn_sum c).differentiableAt (isOpen_Dom.mem_nhds h0)).hasDerivAt
  have hS := Complex.hasSum_deriv_of_summable_norm (summable_uu c)
    (fun n => (gg_diff c n).differentiableOn) isOpen_Dom (fun n _ hs => gg_bound c n hs) h0
  simp_rw [deriv_gg] at hS
  have hS2 : HasSum (fun n => -((Real.log (1 + xx c n) : ℝ) : ℂ))
      (-((Real.log (Real.sinh (c / 2) / (c / 2)) : ℝ) : ℂ)) :=
    (Complex.hasSum_ofReal.2 (euler hc)).neg
  have hval : deriv (fun s => ∑' n, gg c n s) 0 =
      -((Real.log (Real.sinh (c / 2) / (c / 2)) : ℝ) : ℂ) := hS.unique hS2
  have hall := (hd1.add hd2).add (hsum.const_mul (2 : ℂ))
  have hl2 : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    rfl
  have hF : HasDerivAt (FF c) _ 0 := hall
  rw [hF.deriv, hval]
  simp only [mul_zero, neg_zero, zero_mul, Complex.exp_zero, riemannZeta_zero, mul_one, hl2]
  ring

lemma part3 (c : ℝ) (hc : c ≠ 0) : (∃ F, IsContinuation c F) ∧
    ∀ F, IsContinuation c F → -deriv F 0 = ((2 * Real.log |2 * Real.sinh (c / 2)| : ℝ) : ℂ) := by
  have hFF : IsContinuation c (FF c) := ⟨diffOn_FF c, fun s hs hre => agree hc hs hre⟩
  refine ⟨⟨_, hFF⟩, fun G hG => ?_⟩
  have z0 : (3 / 4 + (9 / 10) * Complex.I : ℂ) ∈ Dom := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num
  have heq : Set.EqOn (FF c) G Dom := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((diffOn_FF c).analyticOnNhd isOpen_Dom) (hG.1.analyticOnNhd isOpen_Dom)
      convex_Dom.isPreconnected z0
    have ho : IsOpen (Dom ∩ {s : ℂ | 1 / 2 < s.re}) :=
      isOpen_Dom.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hm : (3 / 4 + (9 / 10) * Complex.I : ℂ) ∈ Dom ∩ {s : ℂ | 1 / 2 < s.re} :=
      ⟨z0, by simp; norm_num⟩
    filter_upwards [ho.mem_nhds hm] with s hs
    rw [agree hc hs.1 hs.2, hG.2 s hs.1 hs.2]
  have hev : FF c =ᶠ[𝓝 0] G := by
    filter_upwards [isOpen_Dom.mem_nhds zero_mem_Dom] with s hs using heq hs
  rw [← hev.deriv_eq, deriv_FF0 hc]
  have key : Real.log (c ^ 2) + 2 * Real.log (Real.sinh (c / 2) / (c / 2)) =
      2 * Real.log |2 * Real.sinh (c / 2)| := by
    have hsh := sinh_half_ne hc
    rw [Real.log_pow, Real.log_abs]
    push_cast
    have : Real.log c + Real.log (Real.sinh (c / 2) / (c / 2)) = Real.log (2 * Real.sinh (c / 2)) := by
      rw [← Real.log_mul hc (div_ne_zero hsh (div_ne_zero hc two_ne_zero))]
      congr 1
      first
        | (field_simp; ring)
        | field_simp
    linarith
  rw [← key]
  push_cast
  ring

/-! ## Direct sums: comparison with Reidemeister torsion -/

lemma one_sub_exp_ne {c : ℝ} (hc : c ≠ 0) : 1 - Real.exp (-c) ≠ 0 := by
  intro h
  have : Real.exp (-c) = 1 := by linarith
  rw [Real.exp_eq_one_iff] at this
  exact hc (by linarith)

lemma log_two_sinh {c : ℝ} (hc : c ≠ 0) :
    2 * Real.log |2 * Real.sinh (c / 2)| = 2 * Real.log |1 - Real.exp (-c)| + c := by
  have h1 : 2 * Real.sinh (c / 2) = Real.exp (c / 2) * (1 - Real.exp (-c)) := by
    rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add, show c / 2 + -c = -(c / 2) by ring]
    ring
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos _),
    Real.log_mul (Real.exp_pos _).ne' (abs_ne_zero.2 (one_sub_exp_ne hc)), Real.log_exp]
  ring

lemma part4 (n : ℕ) (c : Fin n → ℝ) (hc : ∀ j, c j ≠ 0)
    (F : Fin n → ℂ → ℂ) (hF : ∀ j, IsContinuation (c j) (F j)) :
    (∑ j, -deriv (F j) 0 =
        ((2 * Real.log |(1 - hol c).det| - Real.log (hol c).det : ℝ) : ℂ)) ∧
      (∑ j, -deriv (F j) 0 = ((2 * Real.log |(1 - hol c).det| : ℝ) : ℂ) ↔
        (hol c).det = 1) := by
  have hval : ∀ j, -deriv (F j) 0 = ((2 * Real.log |1 - Real.exp (-c j)| + c j : ℝ) : ℂ) :=
    fun j => by rw [(part3 (c j) (hc j)).2 (F j) (hF j), log_two_sinh (hc j)]
  have hdet1 : (1 - hol c).det = ∏ j, (1 - Real.exp (-c j)) := by
    unfold hol
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal]
  have hdet : (hol c).det = Real.exp (-∑ j, c j) := by
    unfold hol
    rw [Matrix.det_diagonal, ← Real.exp_sum, Finset.sum_neg_distrib]
  have hsum : ∑ j, -deriv (F j) 0 =
      ((2 * Real.log |(1 - hol c).det| - Real.log (hol c).det : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl (fun j _ => hval j), hdet1, hdet, Real.log_exp, Finset.abs_prod,
      Real.log_prod (fun j _ => abs_ne_zero.2 (one_sub_exp_ne (hc j))),
      ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    ring
  refine ⟨hsum, ?_⟩
  rw [hsum, Complex.ofReal_inj, hdet]
  constructor
  · intro h
    have : Real.log (Real.exp (-∑ j, c j)) = 0 := by linarith
    rw [Real.log_exp] at this
    rw [this, Real.exp_zero]
  · intro h
    rw [h, Real.log_one, sub_zero]

end OMA.Proof_mo_223893

theorem OMA.solution : type_of% @OMA.S_mo_223893.main :=
  ⟨OMA.Proof_mo_223893.part1, OMA.Proof_mo_223893.part2, OMA.Proof_mo_223893.part3,
    OMA.Proof_mo_223893.part4⟩
