import OMAStatements.S_mo_379590

namespace OMA.P_mo_379590

open OMA.S_mo_379590 Complex MeasureTheory Set Filter Topology

lemma unique {ι : Type} (w : ι → ℂ) (e e' : ℂ) (h : IsRegEuler w e) (h' : IsRegEuler w e') : e = e' := by
  obtain ⟨-, σ, Z, hZ, hs, rfl⟩ := h
  obtain ⟨-, σ', Z', hZ', hs', rfl⟩ := h'
  have key : Z = Z' := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((max σ σ' + 1 : ℝ) : ℂ))
      (fun z _ => hZ.analyticAt z) (fun z _ => hZ'.analyticAt z) ?_
    have ho : IsOpen {s : ℂ | max σ σ' < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show max σ σ' < ((max σ σ' + 1 : ℝ) : ℂ).re by rw [ofReal_re]; linarith)] with s hs1
    exact (hs s (lt_of_le_of_lt (le_max_left _ _) hs1)).unique (hs' s (lt_of_le_of_lt (le_max_right _ _) hs1))
  rw [key]

lemma fin_case {ι : Type} [Fintype ι] (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) : IsRegEuler w (∏ i, w i) := by
  have hd : ∀ i s, HasDerivAt (fun s : ℂ => w i ^ (-s)) (w i ^ (-s) * log (w i) * (-1)) s := by
    intro i s
    exact (hasDerivAt_neg s).const_cpow (Or.inl (hw i))
  refine ⟨hw, 0, fun s => ∑ i, w i ^ (-s), ?_, fun s _ => hasSum_fintype _, ?_⟩
  · intro s
    exact (HasDerivAt.fun_sum fun i _ => hd i s).differentiableAt
  · rw [(HasDerivAt.fun_sum fun i _ => hd i 0).deriv, ← Finset.sum_neg_distrib, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [neg_zero, cpow_zero, one_mul, mul_neg_one, neg_neg, exp_log (hw i)]

lemma sum_case {ι κ : Type} (w : ι → ℂ) (w' : κ → ℂ) (e e' : ℂ) (h : IsRegEuler w e) (h' : IsRegEuler w' e') :
    IsRegEuler (Sum.elim w w') (e * e') := by
  obtain ⟨h0, σ, Z, hZ, hs, rfl⟩ := h
  obtain ⟨h0', σ', Z', hZ', hs', rfl⟩ := h'
  refine ⟨fun i => ?_, max σ σ', fun s => Z s + Z' s, hZ.add hZ', fun s hs1 => ?_, ?_⟩
  · cases i with
    | inl i => exact h0 i
    | inr i => exact h0' i
  · refine HasSum.sum ?_ ?_
    · exact hs s (lt_of_le_of_lt (le_max_left _ _) hs1)
    · exact hs' s (lt_of_le_of_lt (le_max_right _ _) hs1)
  · rw [← exp_add]
    have : deriv (fun s => Z s + Z' s) 0 = deriv Z 0 + deriv Z' 0 :=
      ((hZ 0).hasDerivAt.add (hZ' 0).hasDerivAt).deriv
    rw [this]
    congr 1
    ring

lemma prod_case {ι : Type} (r : ℕ) (w : Fin r → ι → ℂ) (e : Fin r → ℂ) (h : ∀ j, IsRegEuler (w j) (e j)) :
    IsRegEuler (fun p : Fin r × ι => w p.1 p.2) (∏ j, e j) := by
  choose h0 σ Z hZ hs he using h
  refine ⟨fun p => h0 p.1 p.2, ∑ j, |σ j|, fun s => ∑ j, Z j s, ?_, fun s hs1 => ?_, ?_⟩
  · exact Differentiable.fun_sum fun j _ => hZ j
  · have h1 : ∀ j, HasSum (fun p : Fin r × ι => if p.1 = j then w p.1 p.2 ^ (-s) else 0) (Z j s) := by
      intro j
      have h2 : σ j < s.re := by
        refine lt_of_le_of_lt ((le_abs_self _).trans ?_) hs1
        exact Finset.single_le_sum (f := fun j => |σ j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      have h3 : Function.Injective (fun i : ι => (j, i)) := fun a b h => congrArg Prod.snd h
      refine (h3.hasSum_iff ?_).1 ?_
      · rintro ⟨j', i⟩ hp
        refine if_neg fun hj => hp ⟨i, ?_⟩
        exact Prod.ext hj.symm rfl
      · refine (hs j s h2).congr_fun fun i => ?_
        simp
    have h4 := hasSum_sum (s := Finset.univ) fun j _ => h1 j
    refine h4.congr_fun fun p => ?_
    simp
  · have h1 : deriv (fun s => ∑ j, Z j s) 0 = ∑ j, deriv (Z j) 0 :=
      (HasDerivAt.fun_sum fun j _ => (hZ j 0).hasDerivAt).deriv
    rw [h1, ← Finset.sum_neg_distrib, exp_sum]
    exact Finset.prod_congr rfl fun j _ => he j

/-! ### The Gamma integral with a complex scale -/

lemma int_aux (σ b : ℝ) (hσ : 0 < σ) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * Real.exp (-b * t)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := σ - 1) (p := 1) (b := b) (by linarith) one_pos hb
  simpa using this

lemma norm_int (s z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) * exp (-(z * t))‖ = t ^ (s.re - 1) * Real.exp (-z.re * t) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, norm_exp]
  simp

lemma meas_int (s z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1) * exp (-(z * t))) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  have h1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (s - 1)) t :=
    (continuousAt_cpow_const (Or.inl (by simpa using ht))).comp continuous_ofReal.continuousAt
  have h2 : Continuous fun t : ℝ => exp (-(z * t)) := by fun_prop
  exact (h1.mul h2.continuousAt).continuousWithinAt

lemma integrable_int (s z : ℂ) (hs : 0 < s.re) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * exp (-(z * t))) (Ioi 0) := by
  refine Integrable.mono' (int_aux s.re z.re hs hz) (meas_int s z) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (norm_int s z ht).le

lemma gamma_diff (s : ℂ) (hs : 0 < s.re) (z : ℂ) (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(z * t))) z := by
  have hU : {w : ℂ | z.re / 2 < w.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (show z.re / 2 < z.re by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (𝕜 := ℂ)
    (F := fun (z : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * exp (-(z * t)))
    (F' := fun (z : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * (exp (-(z * t)) * (-(1 * t))))
    (bound := fun t => t ^ ((s.re + 1) - 1) * Real.exp (-(z.re / 2) * t)) (x₀ := z) hU
    (Eventually.of_forall fun w => meas_int s w) (integrable_int s z hs hz) ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt
  · have h1 : Continuous fun t : ℝ => (-(1 * (t : ℂ))) := by fun_prop
    have := (meas_int s z).mul h1.aestronglyMeasurable
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.mul_apply]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht' : (0 : ℝ) < t := ht
    have e : (t : ℂ) ^ (s - 1) * (exp (-(w * t)) * (-(1 * t))) = ((t : ℂ) ^ (s - 1) * exp (-(w * t))) * (-(t : ℂ)) := by ring
    rw [e, norm_mul, norm_int s w ht', norm_neg, norm_real, Real.norm_of_nonneg ht'.le]
    have e2 : t ^ (s.re + 1 - 1) = t ^ (s.re - 1) * t := by
      rw [show s.re + 1 - 1 = (s.re - 1) + 1 by ring, Real.rpow_add_one ht'.ne']
    rw [e2]
    have e3 : Real.exp (-w.re * t) ≤ Real.exp (-(z.re / 2) * t) := by
      refine Real.exp_le_exp.2 ?_
      have : z.re / 2 < w.re := hw
      nlinarith
    have e4 : 0 ≤ t ^ (s.re - 1) * t := mul_nonneg (Real.rpow_nonneg ht'.le _) ht'.le
    calc t ^ (s.re - 1) * Real.exp (-w.re * t) * t = t ^ (s.re - 1) * t * Real.exp (-w.re * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e3 e4
  · exact int_aux (s.re + 1) (z.re / 2) (by linarith) (by linarith)
  · refine Eventually.of_forall fun t w _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -(w * t)) (-(1 * t)) w := ((hasDerivAt_id w).mul_const (t : ℂ)).neg
    exact h1.cexp.const_mul _

lemma gamma_int (s : ℂ) (hs : 0 < s.re) (z : ℂ) (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(z * t)) = z ^ (-s) * Gamma s := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have a1 : AnalyticOnNhd ℂ (fun z : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(z * t))) {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd (fun w hw => (gamma_diff s hs w hw).differentiableWithinAt) ho
  have a2 : AnalyticOnNhd ℂ (fun z : ℂ => z ^ (-s) * Gamma s) {w : ℂ | 0 < w.re} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) ho
    have : DifferentiableAt ℂ (fun z : ℂ => z ^ (-s)) w :=
      ((hasDerivAt_id w).cpow_const (Or.inl hw)).differentiableAt
    exact (this.mul_const _).differentiableWithinAt
  have hf : ∃ᶠ w in 𝓝[≠] (1 : ℂ), ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(w * t)) = w ^ (-s) * Gamma s := by
    have h1 : Tendsto (fun n : ℕ => (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h2 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h2
        have h3 := (continuous_ofReal.tendsto (1 : ℝ)).comp h2
        rw [ofReal_one] at h3
        exact h3
      · have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        intro h
        have h5 : (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by rw [ofReal_one]; exact h
        have h6 := ofReal_injective h5
        linarith
    refine h1.frequently (Frequently.of_forall fun n => ?_)
    have h4 : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    rw [integral_cpow_mul_exp_neg_mul_Ioi hs h4, one_div, inv_cpow, cpow_neg]
    rw [arg_ofReal_of_nonneg h4.le]
    exact Real.pi_pos.ne
  exact a1.eqOn_of_preconnected_of_frequently_eq a2 hc (show (0 : ℝ) < (1 : ℂ).re by simp) hf hz

/-! ### The entire function -/

/-- The Dirichlet type series on the dual side. -/
noncomputable def D (x s : ℂ) : ℂ := ∑' m : ℕ, ((m : ℂ) + 1) ^ (s - 1) * exp (-(x * ((m : ℂ) + 1)))

lemma D_bound (x : ℂ) (hx : 0 < x.re) (k : ℕ) (s : ℂ) (hs : s.re < k) (m : ℕ) :
    ‖((m : ℂ) + 1) ^ (s - 1) * exp (-(x * ((m : ℂ) + 1)))‖ ≤
      ((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-x.re * ((m + 1 : ℕ) : ℝ)) := by
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [h2, norm_int s x h1]
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) (by linarith)

lemma D_sum (x : ℂ) (hx : 0 < x.re) (k : ℕ) :
    Summable fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ k * Real.exp (-x.re * ((m + 1 : ℕ) : ℝ)) :=
  (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul k hx)

lemma D_diff (x : ℂ) (hx : 0 < x.re) : Differentiable ℂ (D x) := by
  intro s
  obtain ⟨k, hk⟩ := exists_nat_gt s.re
  have ho : IsOpen {s : ℂ | s.re < k} := isOpen_lt continuous_re continuous_const
  have h := differentiableOn_tsum_of_summable_norm (D_sum x hx k)
    (F := fun (m : ℕ) (s : ℂ) => ((m : ℂ) + 1) ^ (s - 1) * exp (-(x * ((m : ℂ) + 1)))) (U := {s : ℂ | s.re < k}) ?_ ho
    fun m w hw => D_bound x hx k w hw m
  · exact (h s hk).differentiableAt (ho.mem_nhds hk)
  · intro m w _
    have h0 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    have h1 : HasDerivAt (fun s : ℂ => s - 1) 1 w := (hasDerivAt_id w).sub_const 1
    exact ((h1.const_cpow (Or.inl h0)).mul_const _).differentiableAt.differentiableWithinAt

lemma exp_lt (x : ℂ) (hx : 0 < x.re) : ‖exp (-x)‖ < 1 := by
  rw [norm_exp, Real.exp_lt_one_iff, neg_re]
  linarith

lemma one_sub_ne (x : ℂ) (hx : 0 < x.re) : 1 - exp (-x) ≠ 0 := by
  intro h
  have h1 := exp_lt x hx
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

lemma D_zero (x : ℂ) (hx : 0 < x.re) : D x 0 = -log (1 - exp (-x)) := by
  rw [← (hasSum_taylorSeries_neg_log' (exp_lt x hx)).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [zero_sub, cpow_neg_one, ← exp_nat_mul]
  have : ((m + 1 : ℕ) : ℂ) * -x = -(x * ((m : ℂ) + 1)) := by push_cast; ring
  rw [this, div_eq_inv_mul]

lemma Z_deriv (x : ℂ) (hx : 0 < x.re) : HasDerivAt (fun s => (Gamma s)⁻¹ * D x s) (D x 0) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => (Gamma s)⁻¹) 1 0 := by
    have e : (fun s : ℂ => (Gamma s)⁻¹) = fun s => s * (Gamma (s + 1))⁻¹ :=
      funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one
    rw [e]
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gamma (s + 1))⁻¹) 0 :=
      (differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 : ℂ))) 0
    have h3 := (hasDerivAt_id' (0 : ℂ)).fun_mul h2.hasDerivAt
    simpa using h3
  have h4 := h1.fun_mul (D_diff x hx 0).hasDerivAt
  simpa using h4

/-! ### Poisson summation -/

/-- The function on the line. -/
noncomputable def F (x s : ℂ) (t : ℝ) : ℂ := if 0 < t then (t : ℂ) ^ (s - 1) * exp (-(x * t)) else 0

lemma F_cont (x s : ℂ) (hs : 1 < s.re) : Continuous (F x s) := by
  have h1 : Continuous fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ (s - 1) * exp (-(x * t)) := by
    have h2 : Continuous fun t : ℝ => ((max t 0 : ℝ) : ℂ) ^ (s - 1) := by
      have h3 : 0 < (s - 1).re := by simp; linarith
      exact (continuous_ofReal_cpow_const h3).comp (continuous_id.max continuous_const)
    exact h2.mul (by fun_prop)
  refine h1.congr fun t => ?_
  unfold F
  split_ifs with h
  · rw [max_eq_left h.le]
  · have h4 : s - 1 ≠ 0 := by
      intro h5
      have := congrArg re h5
      simp at this
      linarith
    rw [max_eq_right (not_lt.1 h), ofReal_zero, zero_cpow h4, zero_mul]

lemma F_decay (x s : ℂ) (hx : 0 < x.re) (hs : 1 < s.re) :
    F x s =O[cocompact ℝ] fun t : ℝ => |t| ^ (-(2 : ℝ)) := by
  rw [cocompact_eq_atBot_atTop]
  refine Asymptotics.IsBigO.sup ?_ ?_
  · refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact (if_neg (not_lt.2 ht)).symm
  · have h1 := (isLittleO_exp_neg_mul_rpow_atTop hx (-2 - (s.re - 1))).isBigO
    have h2 := (Asymptotics.isBigO_refl (fun t : ℝ => t ^ (s.re - 1)) atTop).mul h1
    have h3 : F x s =O[atTop] fun t : ℝ => t ^ (s.re - 1) * Real.exp (-x.re * t) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [F, if_pos ht, norm_int s x ht, one_mul]
      exact le_abs_self _
    refine (h3.trans h2).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_add ht, abs_of_pos ht]
    congr 1
    ring

lemma mode_re (x : ℂ) (n : ℤ) : (mode x n).re = x.re := by simp [mode]

lemma mode_im (x : ℂ) (n : ℤ) : (mode x n).im = x.im + 2 * Real.pi * n := by simp [mode]

lemma mode_ne (x : ℂ) (hx : 0 < x.re) (n : ℤ) : mode x n ≠ 0 := by
  intro h
  have := mode_re x n
  rw [h, zero_re] at this
  linarith

lemma F_fourier (x s : ℂ) (hx : 0 < x.re) (hs : 1 < s.re) (n : ℤ) :
    FourierTransform.fourier (F x s) (n : ℝ) = mode x n ^ (-s) * Gamma s := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← gamma_int s (by linarith) (mode x n) (by rw [mode_re]; exact hx),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, F, indicator, mem_Ioi]
  split_ifs with h
  · rw [mul_left_comm, ← exp_add]
    congr 2
    simp only [mode]
    push_cast
    ring
  · rw [mul_zero]

lemma mode_summable (x s : ℂ) (hx : 0 < x.re) (hs : 1 < s.re) : Summable fun n : ℤ => mode x n ^ (-s) := by
  have h1 := (Real.summable_one_div_int_add_rpow (x.im / (2 * Real.pi)) s.re).2 hs
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℤ => ((2 * Real.pi) ^ (-s.re) * Real.exp (Real.pi * |s.im|)) * (1 / |(n : ℝ) + x.im / (2 * Real.pi)| ^ s.re))
    (h1.mul_left _) ?_
  have hp : 0 < 2 * Real.pi := by positivity
  have h2 : {n : ℤ | ¬ ‖mode x n ^ (-s)‖ ≤ ((2 * Real.pi) ^ (-s.re) * Real.exp (Real.pi * |s.im|)) *
      (1 / |(n : ℝ) + x.im / (2 * Real.pi)| ^ s.re)} ⊆ {n : ℤ | (n : ℝ) + x.im / (2 * Real.pi) = 0} := by
    intro n hn
    by_contra hne
    refine hn ?_
    have hne' : 0 < |(n : ℝ) + x.im / (2 * Real.pi)| := abs_pos.2 hne
    have hm := mode_ne x hx n
    have e1 : 2 * Real.pi * |(n : ℝ) + x.im / (2 * Real.pi)| ≤ ‖mode x n‖ := by
      refine le_trans (le_of_eq ?_) (abs_im_le_norm _)
      have e0 : (mode x n).im = 2 * Real.pi * ((n : ℝ) + x.im / (2 * Real.pi)) := by
        rw [mode_im]
        field_simp
        ring
      rw [e0, abs_mul, abs_of_pos hp]
    rw [norm_cpow_of_ne_zero hm, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
    have e2 : ‖mode x n‖ ^ (-s.re) ≤ (2 * Real.pi) ^ (-s.re) * (1 / |(n : ℝ) + x.im / (2 * Real.pi)| ^ s.re) := by
      rw [one_div, ← Real.rpow_neg hne'.le, ← Real.mul_rpow hp.le hne'.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) e1 (by linarith)
    have e3 : Real.exp (-(arg (mode x n) * -s.im)) ≤ Real.exp (Real.pi * |s.im|) := by
      refine Real.exp_le_exp.2 ?_
      calc -(arg (mode x n) * -s.im) = arg (mode x n) * s.im := by ring
        _ ≤ |arg (mode x n) * s.im| := le_abs_self _
        _ = |arg (mode x n)| * |s.im| := abs_mul _ _
        _ ≤ Real.pi * |s.im| := mul_le_mul_of_nonneg_right (abs_arg_le_pi _) (abs_nonneg _)
    calc _ ≤ ((2 * Real.pi) ^ (-s.re) * (1 / |(n : ℝ) + x.im / (2 * Real.pi)| ^ s.re)) * Real.exp (Real.pi * |s.im|) :=
          mul_le_mul e2 e3 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  refine Set.Finite.subset ?_ h2
  refine Set.Subsingleton.finite fun a ha b hb => ?_
  have ha' : (a : ℝ) + x.im / (2 * Real.pi) = 0 := ha
  have hb' : (b : ℝ) + x.im / (2 * Real.pi) = 0 := hb
  have : (a : ℝ) = b := by linarith
  exact_mod_cast this

lemma lipschitz (x s : ℂ) (hx : 0 < x.re) (hs : 1 < s.re) :
    HasSum (fun n : ℤ => mode x n ^ (-s)) ((Gamma s)⁻¹ * D x s) := by
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos (by linarith)
  have h1 := mode_summable x s hx hs
  have h2 : Summable fun n : ℤ => FourierTransform.fourier (F x s) (n : ℝ) := by
    refine (h1.mul_right (Gamma s)).congr fun n => ?_
    rw [F_fourier x s hx hs]
  have h3 := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (F_cont x s hs) one_lt_two (F_decay x s hx hs) h2 0
  have h4 : ∑' n : ℤ, F x s (0 + n) = D x s := by
    have hi : Function.Injective fun m : ℕ => ((m : ℤ) + 1) := fun a b h => by
      have : (a : ℤ) + 1 = b + 1 := h
      omega
    rw [D, ← hi.tsum_eq (f := fun n : ℤ => F x s (0 + n))]
    · refine tsum_congr fun m => ?_
      have : (0 : ℝ) < 0 + (((m : ℤ) + 1 : ℤ) : ℝ) := by push_cast; positivity
      rw [F, if_pos this]
      push_cast
      rw [zero_add]
    · intro n hn
      have h5 : (0 : ℝ) < 0 + (n : ℝ) := by
        by_contra h6
        exact hn (if_neg h6)
      rw [zero_add] at h5
      have h7 : 0 < n := by exact_mod_cast h5
      refine ⟨(n - 1).toNat, ?_⟩
      simp only
      omega
  have h5 : ∑' n : ℤ, FourierTransform.fourier (F x s) (n : ℝ) * fourier n ((0 : ℝ) : UnitAddCircle) =
      (∑' n : ℤ, mode x n ^ (-s)) * Gamma s := by
    rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    rw [F_fourier x s hx hs]
    simp
  rw [h4, h5] at h3
  rw [h3, mul_comm (∑' n : ℤ, mode x n ^ (-s)), inv_mul_cancel_left₀ hG]
  exact h1.hasSum

lemma loop_one (x : ℂ) (hx : 0 < x.re) : IsRegEuler (mode x) (1 - exp (-x)) := by
  refine ⟨mode_ne x hx, 1, fun s => (Gamma s)⁻¹ * D x s, ?_, fun s hs => lipschitz x s hx hs, ?_⟩
  · exact differentiable_one_div_Gamma.mul (D_diff x hx)
  · rw [(Z_deriv x hx).deriv, D_zero x hx, neg_neg, exp_log (one_sub_ne x hx)]

lemma normal_one (x : ℂ) (hx : 0 < x.re) :
    IsRegEuler (fun n : {n : ℤ | n ≠ 0} => mode x n) (x / (1 - exp (-x)))⁻¹ := by
  have x0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hm : mode x 0 = x := by simp [mode]
  have hd : HasDerivAt (fun s : ℂ => x ^ (-s)) (x ^ (-(0 : ℂ)) * log x * (-1)) 0 :=
    (hasDerivAt_neg 0).const_cpow (Or.inl x0)
  have hZ : Differentiable ℂ fun s => (Gamma s)⁻¹ * D x s := differentiable_one_div_Gamma.mul (D_diff x hx)
  refine ⟨fun n => mode_ne x hx n, 1, fun s => (Gamma s)⁻¹ * D x s - x ^ (-s), ?_, fun s hs => ?_, ?_⟩
  · intro s
    exact (hZ s).sub ((hasDerivAt_neg s).const_cpow (Or.inl x0)).differentiableAt
  · refine (hasSum_subtype_iff_indicator (f := fun n : ℤ => mode x n ^ (-s)) (s := {n : ℤ | n ≠ 0})).2 ?_
    refine ((lipschitz x s hx hs).sub (hasSum_ite_eq (0 : ℤ) (x ^ (-s)))).congr_fun fun n => ?_
    by_cases h : n = 0
    · subst h
      simp [hm]
    · simp [h]
  · rw [((Z_deriv x hx).fun_sub hd).deriv, D_zero x hx, neg_zero, cpow_zero, inv_div]
    have e : -(-log (1 - exp (-x)) - 1 * log x * -1) = log (1 - exp (-x)) - log x := by ring
    rw [e, exp_sub, exp_log (one_sub_ne x hx), exp_log x0]

lemma todd_series : ∃ T : ℕ → ℂ, T 0 = 1 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ < 2 * Real.pi →
      HasSum (fun n => T n * x ^ n) (x / (1 - exp (-x))) := by
  let f : ℂ → ℂ := fun z => 1 - exp (-z)
  have hf : ∀ z, HasDerivAt f (exp (-z)) z := by
    intro z
    have := ((hasDerivAt_neg z).cexp).const_sub 1
    simpa using this
  have hf0 : f 0 = 0 := by simp [f]
  let g := dslope f 0
  have g0 : g 0 = 1 := by
    change dslope f 0 0 = 1
    rw [dslope_same, (hf 0).deriv]
    simp
  have gx : ∀ z, z ≠ 0 → g z = (1 - exp (-z)) / z := by
    intro z hz
    change dslope f 0 z = _
    rw [dslope_of_ne _ hz, slope_def_field, hf0, sub_zero, sub_zero]
  have hball : Metric.ball (0 : ℂ) (2 * Real.pi) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds _ (by positivity)
  have gd : DifferentiableOn ℂ g (Metric.ball 0 (2 * Real.pi)) :=
    (Complex.differentiableOn_dslope hball).2 fun z _ => (hf z).differentiableAt.differentiableWithinAt
  have gne : ∀ z ∈ Metric.ball (0 : ℂ) (2 * Real.pi), g z ≠ 0 := by
    intro z hz h
    by_cases h0 : z = 0
    · rw [h0, g0] at h
      exact one_ne_zero h
    · rw [gx z h0, div_eq_zero_iff, or_iff_left h0, sub_eq_zero] at h
      obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h.symm
      have h1 : ‖z‖ = |(n : ℝ)| * (2 * Real.pi) := by
        rw [← norm_neg, hn, norm_mul, norm_intCast]
        congr 1
        simp [abs_of_pos Real.pi_pos]
      rw [mem_ball_zero_iff, h1] at hz
      have h2 : |(n : ℝ)| < 1 := by
        by_contra h3
        have := mul_le_mul_of_nonneg_right (not_lt.1 h3) (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        linarith
      have h3 : |n| < 1 := by exact_mod_cast h2
      have h4 : n = 0 := Int.abs_lt_one_iff.1 h3
      rw [h4] at hn
      simp at hn
      exact h0 hn
  have hd : DifferentiableOn ℂ (fun z => (g z)⁻¹) (Metric.ball 0 (2 * Real.pi)) := gd.inv gne
  refine ⟨fun n => ((n.factorial : ℂ))⁻¹ * iteratedDeriv n (fun z => (g z)⁻¹) 0, ?_, fun x hx0 hx => ?_⟩
  · simp [g0]
  · have h1 := Complex.hasSum_taylorSeries_on_ball hd (z := x) (mem_ball_zero_iff.2 hx)
    simp only [gx x hx0, inv_div] at h1
    refine h1.congr_fun fun n => ?_
    simp only [sub_zero, smul_eq_mul]
    ring

end OMA.P_mo_379590

open OMA.P_mo_379590 OMA.S_mo_379590 in
theorem OMA.solution : type_of% @OMA.S_mo_379590.main := by
  refine ⟨fun ι w e e' h h' => unique w e e' h h', ?_, fun ι κ w w' e e' h h' => sum_case w w' e e' h h', ?_, ?_, todd_series⟩
  · intro ι _ w hw
    exact fin_case w hw
  · intro r x hx
    exact prod_case r (fun j => mode (x j)) _ fun j => loop_one (x j) (hx j)
  · intro r x hx
    have h := prod_case r (fun (j : Fin r) (n : {n : ℤ | n ≠ 0}) => mode (x j) n) _ fun j => normal_one (x j) (hx j)
    rw [Finset.prod_inv_distrib] at h
    exact h
