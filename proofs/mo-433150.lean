import OMAStatements.S_mo_433150

namespace OMA.S_mo_433150
noncomputable section
open MeasureTheory Filter Set Real
open scoped ArithmeticFunction.Moebius Topology

private lemma logs {x : ℝ} (hx : exp 1 ≤ x) : 1 ≤ log x ∧ 1 ≤ x := by
  exact ⟨(le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx,
    (one_le_exp_iff.mpr zero_le_one).trans hx⟩

private lemma cutdata {t : ℝ} (ht : exp 1 ≤ t) :
    exp 1 ≤ cutoff t ∧ ∀ u, cutoff t ≤ u →
      t^4 ≤ exp ((log u)^((7:ℝ)/4)⁻¹) := by
  have ht' := (logs ht).1
  have h : 1 ≤ 4 * log t := by linarith
  have hc : exp 1 ≤ cutoff t := exp_le_exp.mpr (one_le_rpow h (by norm_num))
  refine ⟨hc, fun u hu => ?_⟩
  have e : (4 * log t) ^ ((7:ℝ)/4) ≤ log u :=
    (le_log_iff_exp_le ((exp_pos _).trans_le (hc.trans hu))).mpr hu
  have e' := rpow_le_rpow (by positivity) e (show 0 ≤ ((7:ℝ)/4)⁻¹ by norm_num)
  rw [rpow_rpow_inv (by linarith) (by norm_num)] at e'
  have h4 := exp_nat_mul (log t) 4
  rw [exp_log ((exp_pos _).trans_le ht)] at h4
  rw [← h4]
  exact exp_le_exp.mpr (by simpa using e')

private lemma budget {t C : ℝ} (ht : exp 1 ≤ t) (hC : 0 < C) (hM : MertensBound C)
    {u : ℝ} (hu : cutoff t ≤ u) :
    ‖mertensSum u‖ ≤ C / t^4 * u / (log u)^2 := by
  obtain ⟨hc, he⟩ := cutdata ht
  have ut := (logs (hc.trans hu)).2
  have tp := (exp_pos _).trans_le ht
  apply (hM u (hc.trans hu)).trans
  calc
    _ ≤ C * u / (log u)^2 / t^4 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (he u hu)
    _ = _ := by ring

private lemma primitive {x y : ℝ} (hx : exp 1 ≤ x) (hxy : x ≤ y) :
    IntegrableOn (fun u => u⁻¹ / (log u)^2) (Ioc x y) ∧
      (∫ u in Ioc x y, u⁻¹ / (log u)^2) ≤ 1 := by
  have hpos : ∀ u ∈ Icc x y, 0 < u ∧ 0 < log u := by
    intro u hu
    exact ⟨(exp_pos _).trans_le (hx.trans hu.1), zero_lt_one.trans_le (logs (hx.trans hu.1)).1⟩
  have hcon : ContinuousOn (fun u => u⁻¹ / (log u)^2) (Icc x y) :=
    (continuousOn_id.inv₀ (fun u hu => (hpos u hu).1.ne')).div
      ((continuousOn_id.log (fun u hu => (hpos u hu).1.ne')).pow 2)
      (fun u hu => pow_ne_zero _ (hpos u hu).2.ne')
  have hi : IntegrableOn (fun u => u⁻¹ / (log u)^2) (Icc x y) := hcon.integrableOn_Icc
  refine ⟨hi.mono_set Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le hxy]
  have hd : ∀ u ∈ uIcc x y,
      HasDerivAt (fun z => -(log z)⁻¹) (u⁻¹ / (log u)^2) u := by
    rw [uIcc_of_le hxy]
    intro u hu
    simpa [neg_div] using!
      ((hasDerivAt_log (hpos u hu).1.ne').inv (hpos u hu).2.ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr hi)]
  have h1 := inv_le_one_of_one_le₀ (logs hx).1
  have h2 := inv_nonneg.mpr (zero_le_one.trans (logs (hx.trans hxy)).1)
  linarith

private lemma notzero {s : ℂ} (hs : 1 ≤ s.re) : s ≠ 0 := by
  intro he
  norm_num [he] at hs

private lemma weight_deriv {s : ℂ} (hs : 1 ≤ s.re) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (weight s) (-s * (u:ℂ)^(-s-1)) u :=
  hasDerivAt_ofReal_cpow_const hu.ne' (neg_ne_zero.mpr (notzero hs))

private lemma effects {t C : ℝ} (ht : exp 1 ≤ t) (hC : 0 < C) (hM : MertensBound C)
    {s : ℂ} (hs : 1 ≤ s.re) {u : ℝ} (hu : cutoff t ≤ u) :
    ‖weight s u * mertensSum u‖ ≤ C/t^4 ∧
    ‖deriv (weight s) u * mertensSum u‖ ≤ (‖s‖ * (C/t^4)) * (u⁻¹ / (log u)^2) := by
  have h := (cutdata ht).1.trans hu
  have hu₁ := (logs h).2
  have hl := (logs h).1
  have up : 0 < u := zero_lt_one.trans_le hu₁
  have tp := (exp_pos _).trans_le ht
  have freq : u ^ (-s).re ≤ u⁻¹ := by
    rw [Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hu₁ (neg_le_neg hs)
  have slope : u ^ (-s-1).re ≤ (u^2)⁻¹ := by
    rw [Complex.sub_re, Complex.neg_re, Complex.one_re]
    calc
      _ ≤ u ^ (-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le hu₁ (by linarith)
      _ = _ := by rw [Real.rpow_neg up.le]; norm_num
  have hm := budget ht hC hM hu
  constructor
  · rw [norm_mul, weight, Complex.norm_cpow_eq_rpow_re_of_pos up]
    have hml : ‖mertensSum u‖ ≤ C / t^4 * u :=
      hm.trans (div_le_self (by positivity) (one_le_pow₀ hl))
    calc
      _ ≤ u⁻¹ * (C/t^4 * u) := mul_le_mul freq hml (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  · rw [(weight_deriv hs up).deriv, norm_mul, norm_mul, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos up]
    calc
      _ ≤ ‖s‖ * (u^2)⁻¹ * (C/t^4 * u / (log u)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left slope (norm_nonneg _)) hm
          (norm_nonneg _) (by positivity)
      _ = _ := by field_simp

private lemma diff_poly {x y : ℝ} (hxy : x ≤ y) (s : ℂ) :
    poly s y - poly s x = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, weight s n * mob n := by
  have h := Nat.floor_le_floor hxy
  have he : Finset.Icc 0 ⌊y⌋₊ = Finset.Icc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊) := by
    simp only [Finset.disjoint_left, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [poly, poly, he, Finset.sum_union hd, add_sub_cancel_left]

private lemma abel {t C : ℝ} (ht : exp 1 ≤ t) (hC : 0 < C) (hM : MertensBound C)
    {s : ℂ} (hs : 1 ≤ s.re) {y : ℝ} (hy : cutoff t ≤ y) :
    ‖poly s y - poly s (cutoff t)‖ ≤ (2 + ‖s‖) * (C/t^4) := by
  let x := cutoff t
  have hx : exp 1 ≤ x := (cutdata ht).1
  have hp : 0 < x := (exp_pos _).trans_le hx
  have hdiff : ∀ u ∈ Icc x y, DifferentiableAt ℝ (weight s) u :=
    fun _ hu => (weight_deriv hs (hp.trans_le hu.1)).differentiableAt
  have hint : IntegrableOn (deriv (weight s)) (Icc x y) := by
    have hh : ContinuousOn (fun u : ℝ => -s * (u:ℂ)^(-s-1)) (Icc x y) :=
      continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.cpow_const
        (fun _ hu => Complex.ofReal_mem_slitPlane.mpr (hp.trans_le hu.1)))
    exact (hh.congr (fun _ hu => (weight_deriv hs (hp.trans_le hu.1)).deriv)).integrableOn_Icc
  rw [diff_poly hy, sum_mul_eq_sub_sub_integral_mul mob hp.le hy hdiff hint]
  let D := ‖s‖ * (C/t^4)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hI : ‖∫ u in Ioc x y, deriv (weight s) u * mertensSum u‖ ≤ D := by
    obtain ⟨hg,hg'⟩ := primitive hx hy
    apply (norm_integral_le_of_norm_le (hg.const_mul D) ?_).trans
    · rw [MeasureTheory.integral_const_mul]
      exact mul_le_of_le_one_right hD hg'
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (effects ht hC hM hs hu.1.le).2
  have hL := (effects ht hC hM hs (le_refl (cutoff t))).1
  have hR := (effects ht hC hM hs hy).1
  apply (norm_sub_le ..).trans
  apply (add_le_add ((norm_sub_le ..).trans (add_le_add hR hL)) hI).trans
  dsimp [D]
  exact le_of_eq (by ring)

private lemma poly_lim {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => poly s n) atTop (𝓝 (riemannZeta s)⁻¹) := by
  have h0 : mob 0 = 0 := by simp [mob]
  have hM : LSeriesSummable mob s := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hL : riemannZeta s * LSeries mob s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have he : LSeries mob s = (riemannZeta s)⁻¹ :=
    eq_inv_of_mul_eq_one_right hL
  have h : HasSum (LSeries.term mob s) (LSeries mob s) := hM.LSeriesHasSum
  rw [← he]
  have hsum := h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply hsum.congr'
  filter_upwards with n
  simp only [Function.comp_apply, Nat.range_succ_eq_Icc_zero, poly, Nat.floor_natCast]
  apply Finset.sum_congr rfl
  intro i _
  rw [LSeries.term_def₀ h0, weight, Complex.ofReal_natCast, mul_comm]

private lemma inside {t C : ℝ} (ht : exp 1 ≤ t) (hC : 0 < C) (hM : MertensBound C)
    {s : ℂ} (hs : 1 < s.re) :
    ‖(riemannZeta s)⁻¹ - poly s (cutoff t)‖ ≤ (2 + ‖s‖) * (C/t^4) := by
  apply le_of_tendsto ((poly_lim hs).sub_const (poly s (cutoff t))).norm
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (cutoff t))]
    with n hn
  exact abel ht hC hM hs.le hn

private lemma contin {s : ℂ} (hs : 1 ≤ s.re) (x : ℝ) :
    ContinuousAt (fun z => poly z x) s := by
  unfold poly weight
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun n _ => ?_
  exact (continuousAt_id.neg.const_cpow (Or.inr (neg_ne_zero.mpr (notzero hs)))).mul
    continuousAt_const

private lemma boundary {t C : ℝ} (ht : exp 1 ≤ t) (hC : 0 < C) (hM : MertensBound C)
    {s : ℂ} (hs : s.re = 1) (hs1 : s ≠ 1) :
    ‖(riemannZeta s)⁻¹ - poly s (cutoff t)‖ ≤ (2 + ‖s‖) * (C/t^4) := by
  have hz := (differentiableAt_riemannZeta hs1).continuousAt.inv₀
    (riemannZeta_ne_zero_of_one_le_re hs.ge)
  have hε : Tendsto (fun u : ℝ => s + u) (𝓝[>] 0) (𝓝 s) := by
    have hu : Tendsto (fun u : ℝ => s + (u:ℂ)) (𝓝 0) (𝓝 (s + (↑(0:ℝ):ℂ))) :=
      (continuous_const.add Complex.continuous_ofReal).continuousAt
    simpa using hu.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := (hz.sub (contin hs.ge (cutoff t))).norm.tendsto.comp hε
  have hr := ((hε.norm.const_add 2).mul_const (C/t^4))
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  exact inside ht hC hM (s := s + u) (by simp [hs,hu'])

end
end OMA.S_mo_433150

open OMA.S_mo_433150 in
theorem OMA.solution : type_of% @OMA.S_mo_433150.main := by
  intro C hC hM t ht s
  have hs : s.re = 1 := by simp [s]
  have ht₁ := (logs ht).2
  have ht' : 0 < t := zero_lt_one.trans_le ht₁
  have hne : s ≠ 1 := by
    intro he
    have hi := congrArg Complex.im he
    simp [s,ht'.ne'] at hi
  apply (boundary ht hC hM hs hne).trans
  have hn : ‖s‖ ≤ 1 + t := by
    apply (norm_add_le (1:ℂ) (t * Complex.I)).trans
    simp [Real.norm_eq_abs,abs_of_pos ht']
  calc
    _ ≤ (4 * t) * (C / t^4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp
