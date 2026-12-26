import OMAReductions.R_mo_87240_R1
import Mathlib

-- Credit: @longvvy

/-!
# Frequency of primes congruent to 1

For each positive modulus q, apply a Fourier argument to the bounded function
  g(t) = exp(-t) ψq(exp t) - 1/φ(q)  for t > 0,
extended by zero on the left. Its Laplace transform has a continuous boundary
value by the pole subtraction in Mathlib's PrimesInAP. Fourier inversion and
the Riemann–Lebesgue lemma give decay after smoothing at each fixed scale.
Monotonicity of ψq then gives the unsmoothed limit. The final estimates
remove prime powers and logarithmic weights and account for the initial skip.
-/

open Filter Topology MeasureTheory Real FourierTransform Set
open scoped SchwartzMap ContDiff
noncomputable section
namespace PrimeWalkAP

private lemma swapFT {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ y, 𝓕 f y * g y) = ∫ x, f x * 𝓕 g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := LinearMap.mul ℝ ℝ) Real.continuous_fourierChar
    (show Continuous (fun p : ℝ × ℝ => p.1 * p.2) by fun_prop) hf hg
  simp only [Real.fourier_real_eq, VectorFourier.fourierIntegral, LinearMap.flip_apply,
    LinearMap.mul_apply', smul_eq_mul] at h ⊢
  simpa only [mul_comm] using h

private lemma bump :
    ∃ φ : ℝ → ℂ, Continuous φ ∧ HasCompactSupport φ ∧
      Integrable (𝓕 φ) ∧ (∫ y, 𝓕 φ y) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℂ := fun x => (b x : ℂ)
  have hc : HasCompactSupport φ := b.hasCompactSupport.comp_left (by simp : Complex.ofReal 0 = 0)
  have hd : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp b.contDiff
  let f := hc.toSchwartzMap hd
  have hfi : Integrable (𝓕 φ) := by
    change Integrable (𝓕 (⇑f))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  refine ⟨φ, hd.continuous, hc, hfi, ?_⟩
  have h := congrFun (hd.continuous.fourierInv_fourier_eq
    (hd.continuous.integrable_of_hasCompactSupport hc) hfi) 0
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  have hb : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  simpa [φ, hb] using h

private def damp (g : ℝ → ℝ) (a x : ℝ) : ℂ :=
  (g x : ℂ) * Complex.exp (-a * (x : ℂ))

private lemma damp_bound {g : ℝ → ℝ} {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C)
    (hz : ∀ x ≤ 0, g x = 0) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : ‖damp g a x‖ ≤ C := by
  by_cases hx : x ≤ 0
  · simpa [damp, hz x hx] using (show 0 ≤ C from (norm_nonneg _).trans (hb x))
  rw [damp, norm_mul, Complex.norm_real, Complex.norm_exp]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith))).trans (hb x)

private lemma damp_int {g : ℝ → ℝ} {C : ℝ} (hm : Measurable g) (hb : ∀ x, ‖g x‖ ≤ C)
    (hz : ∀ x ≤ 0, g x = 0) {a : ℝ} (ha : 0 < a) : Integrable (damp g a) := by
  have hi := (integrableOn_exp_mul_complex_Ioi (a := -(a : ℂ)) (by simpa using ha) 0)
  have hh := (integrable_indicator_iff measurableSet_Ioi).2 hi
  refine (hh.bdd_mul (f := fun x => (g x : ℂ)) (by fun_prop)
    (c := C) (ae_of_all _ fun x => by simpa using hb x)).congr (ae_of_all _ fun x => ?_)
  by_cases hx : 0 < x
  · simp [damp, hx]
  · simp [damp, hz x (not_lt.mp hx)]

private lemma ft_shift (f : ℝ → ℂ) (R t v : ℝ) (hR : 0 < R) :
    𝓕 (fun y => f (t + y / R)) v =
    Complex.exp ((↑(-2 * π * v * (-(R*t))) : ℂ) * Complex.I) * ((R : ℂ) * 𝓕 f (R*v)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let h := fun x : ℝ => Complex.exp ((↑(-2 * π * x * (R*v)) : ℂ) * Complex.I) * f x
  have hs := Measure.integral_comp_div (fun x => h (t + x)) R
  rw [integral_add_left_eq_self h, abs_of_pos hR, Complex.real_smul] at hs
  change _ = _ * ((R : ℂ) * ∫ x, h x)
  rw [← hs, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  dsimp [h]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp
  ring

/-- Pair the damped transform with a compactly supported test function,
take the damping to zero, then let the translation go to infinity. -/
private lemma smooth {g : ℝ → ℝ} {C : ℝ} (hm : Measurable g) (hb : ∀ x, ‖g x‖ ≤ C)
    (hz : ∀ x ≤ 0, g x = 0)
    {F : ℝ → ℝ → ℂ} (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (he : ∀ a > 0, ∀ v, 𝓕 (damp g a) v = F a v)
    {φ : ℝ → ℂ} (hp : Continuous φ) (hk : HasCompactSupport φ)
    (hi : Integrable (𝓕 φ)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ => ∫ y, 𝓕 φ y * (g (t + y / R) : ℂ)) atTop (𝓝 0) := by
  let H := fun a v : ℝ => φ v * ((R : ℂ) * F a (R*v))
  have hs : Continuous (fun p : ℝ × ℝ => H p.1 p.2) :=
    (hp.comp continuous_snd).mul (continuous_const.mul
      (hc.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))))
  have key (t : ℝ) : (∫ y, 𝓕 φ y * (g (t + y / R) : ℂ)) = 𝓕 (H 0) (-(R*t)) := by
    let D := fun (a y : ℝ) => 𝓕 φ y * damp g a (t + y / R)
    have hD : Tendsto (fun a => ∫ y, D a y) (𝓝[>] 0)
        (𝓝 (∫ y, 𝓕 φ y * (g (t + y / R) : ℂ))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖𝓕 φ y‖ * C)
      · exact Eventually.of_forall fun a => hi.aestronglyMeasurable.mul
          (by unfold damp; fun_prop)
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact ae_of_all _ fun y => by
          dsimp only [D]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (damp_bound hb hz (le_of_lt ha) _) (norm_nonneg _)
      · exact hi.norm.mul_const C
      · filter_upwards with y
        have ht : Continuous (fun a => D a y) := by unfold D damp; fun_prop
        simpa [D, damp] using ht.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    let phase := fun v : ℝ => Complex.exp (↑(-2 * π * v * (-(R*t))) * Complex.I)
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1) |>.prod hk).exists_bound_of_continuousOn
      hs.continuousOn
    have hH : Tendsto (fun a => ∫ v, phase v * H a v) (𝓝[>] 0)
        (𝓝 (∫ v, phase v * H 0 v)) := by
      apply tendsto_integral_filter_of_dominated_convergence
        ((tsupport φ).indicator fun _ => M)
      · exact Eventually.of_forall fun a => (show Continuous (fun v => phase v * H a v) from
          (by unfold phase; fun_prop : Continuous phase).mul
            (hs.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
        filter_upwards with v
        by_cases hv : v ∈ tsupport φ
        · unfold phase
          rw [indicator_of_mem hv, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          exact hM (a,v) ⟨⟨ha.1.le,ha.2⟩,hv⟩
        · simp [H, image_eq_zero_of_notMem_tsupport hv, hv]
      · exact (integrable_indicator_iff hk.measurableSet).2
          (integrableOn_const hk.measure_lt_top.ne)
      · filter_upwards with v
        exact (continuous_const.mul (hs.comp (continuous_id.prodMk continuous_const))).continuousWithinAt
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine tendsto_nhds_unique hD (hH.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with a ha
    dsimp only [D]
    rw [swapFT (hp.integrable_of_hasCompactSupport hk)
      ((integrable_comp_div_iff _ hR.ne').2 ((damp_int hm hb hz ha).comp_add_left t))]
    apply integral_congr_ae
    filter_upwards with v
    rw [ft_shift _ _ _ _ hR, he a ha]
    unfold phase H
    ring
  simp_rw [key]
  exact (Real.zero_at_infty_fourier (H 0)).comp
    ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hR)).mono_right atBot_le_cocompact)

/-- Extract the two extremal limits using narrow translates just to the
right of a near-maximum and just to the left of a near-minimum. -/
private lemma extremal {g : ℝ → ℝ} {C c : ℝ} (hm : Measurable g) (hb : ∀ x, ‖g x‖ ≤ C)
    (hmono : MonotoneOn (fun x => (g x + c) * exp x) (Ioi 0))
    {K : ℝ → ℂ} (hi : Integrable K) (h1 : (∫ y, K y) = 1)
    (hs : ∀ R : ℝ, 0 < R →
      Tendsto (fun t : ℝ => ∫ y, K y * (g (t + y / R) : ℂ)) atTop (𝓝 0))
    (s : ℝ) (hsign : s = 1 ∨ s = -1) :
    ∀ b : ℝ, 0 < b → ∀ᶠ x in atTop, s * g x < b := by
  let u := fun x => s * g x
  have hU : ∀ x, |u x| ≤ C := fun x => by
    rcases hsign with h|h <;> simpa [u, h, Real.norm_eq_abs] using hb x
  have hu : IsBoundedUnder (· ≤ ·) atTop u :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun x => (abs_le.mp (hU x)).2)
  have hl : IsBoundedUnder (· ≥ ·) atTop u :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun x => (abs_le.mp (hU x)).1)
  let L := limsup u atTop
  let r := fun n : ℕ => (n : ℝ) + 1
  have hr (n) : 0 < r n := by unfold r; positivity
  have hr' : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let d := fun n => s / r n
  let J := fun n (x : ℝ) => ∫ y, K y * (g (x + d n + y / (r n)^2) : ℂ)
  have pick (n : ℕ) : ∃ x, (L - 1 / r n < u x) ∧ r n < x ∧ ‖J n x‖ < 1 / r n := by
    have hpos := one_div_pos.mpr (hr n)
    have hJ : Tendsto (J n) atTop (𝓝 0) :=
      (hs _ (pow_pos (hr n) 2)).comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hfreq : ∃ᶠ x in atTop, L - 1 / r n < u x :=
      frequently_lt_of_lt_limsup hl.isCoboundedUnder_le (sub_lt_self _ hpos)
    exact (hfreq.and_eventually ((eventually_gt_atTop (r n)).and
      (by simpa [dist_zero_right] using (Metric.tendsto_nhds.mp hJ _ hpos)))).exists
  choose x hx using pick
  have hxt : Tendsto x atTop atTop := tendsto_atTop_mono (fun n => (hx n).2.1.le) hr'
  have hzero : Tendsto (fun n => 1 / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr'
  have hux : Tendsto (fun n => u (x n)) atTop (𝓝 L) := by
    refine tendsto_order.mpr ⟨fun b hb' => ?_, fun b hb' =>
      hxt.eventually (eventually_lt_of_limsup_lt hb' hu)⟩
    have ht : Tendsto (fun n => L - 1/r n) atTop (𝓝 L) :=
      by simpa using (tendsto_const_nhds (x := L)).sub hzero
    filter_upwards [ht.eventually (lt_mem_nhds hb')] with n hn using hn.trans (hx n).1
  have hlim (y : ℝ) : Tendsto (fun n => u (x n + d n + y/(r n)^2)) atTop (𝓝 L) := by
    let z := fun n => x n + d n + y/(r n)^2
    have hd : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr'
    have hy : Tendsto (fun n => y/(r n)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hr')
    have hzt : Tendsto z atTop atTop := (hxt.atTop_add hd).atTop_add hy
    have he : Tendsto (fun n => exp (x n - z n)) atTop (𝓝 1) := by
      simp only [z, show ∀ a b c : ℝ, a - (a + b + c) = -(b+c) by intros; ring]
      simpa using (hd.add hy).neg.rexp
    have ht : Tendsto (fun n => (u (x n) + s*c) * exp (x n - z n) - s*c) atTop (𝓝 L) :=
      by simpa using ((hux.add_const (s*c)).mul he).sub_const (s*c)
    refine tendsto_order.mpr ⟨fun b hb' => ?_, fun b hb' =>
      hzt.eventually (eventually_lt_of_limsup_lt hb' hu)⟩
    filter_upwards [ht.eventually (lt_mem_nhds hb'), hxt.eventually (eventually_gt_atTop 0),
      hzt.eventually (eventually_gt_atTop 0), hr'.eventually (eventually_gt_atTop |y|)]
      with n hn hx' hz' hrn
    apply hn.trans_le
    change _ ≤ u (z n)
    rw [exp_sub, ← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ (exp_pos _)]
    have hnr := hr n
    have hy' := abs_lt.mp hrn
    dsimp [u]
    rcases hsign with h|h
    · have hxz : x n ≤ z n := by
        dsimp [z,d]
        rw [h]
        field_simp
        linarith
      rw [h]
      linarith [show (g (x n) + c) * exp (x n) ≤ (g (z n) + c) * exp (z n) from
        hmono hx' hz' hxz]
    · have hzx : z n ≤ x n := by
        dsimp [z,d]
        rw [h]
        field_simp
        linarith
      rw [h]
      linarith [show (g (z n) + c) * exp (z n) ≤ (g (x n) + c) * exp (x n) from
        hmono hz' hx' hzx]
  have hgt (y : ℝ) : Tendsto (fun n => g (x n + d n + y/(r n)^2)) atTop (𝓝 (s*L)) := by
    rcases hsign with h|h
    · simpa [u,h] using hlim y
    · simpa [u,h] using (hlim y).neg
  have hJ : Tendsto (fun n => J n (x n)) atTop (𝓝 (∫ y, K y * (↑(s*L) : ℂ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖K y‖ * C)
    · exact Eventually.of_forall fun n => hi.aestronglyMeasurable.mul ((Complex.continuous_ofReal.measurable.comp (hm.comp (by fun_prop))).aestronglyMeasurable)
    · refine Eventually.of_forall fun n => ae_of_all _ fun y => ?_
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · exact hi.norm.mul_const C
    · exact ae_of_all _ fun y => tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hgt y))
  rw [integral_mul_const, h1, one_mul] at hJ
  have hj0 : Tendsto (fun n => J n (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (hx n).2.2.le) hzero
  have hsl : s * L = 0 := by exact_mod_cast tendsto_nhds_unique hJ hj0
  have hL : L = 0 := (mul_eq_zero.mp hsl).resolve_left (by rcases hsign with h|h <;> simp [h])
  intro b hb'
  exact eventually_lt_of_limsup_lt (show L < b by rwa [hL]) hu

open ArithmeticFunction.vonMangoldt

private def ψq (q : ℕ) (x : ℝ) :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass (1 : ZMod q) k

private lemma interval_eq (n : ℕ) :
    Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k
  simp [Nat.succ_le_iff]

private lemma ψq_nonneg (q : ℕ) (x : ℝ) : 0 ≤ ψq q x :=
  Finset.sum_nonneg fun _ _ => residueClass_nonneg _ _

private lemma ψq_mono (q : ℕ) : Monotone (ψq q) := by
  intro x y h
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono h)) fun k _ _ => residueClass_nonneg _ _

private lemma ψq_le (q : ℕ) {x : ℝ} (hx : 0 ≤ x) : ψq q x ≤ (log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [ψq, interval_eq]
  exact Finset.sum_le_sum fun n _ => residueClass_le _ n

private def err (q : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then ψq q (exp x) / exp x - (q.totient : ℝ)⁻¹ else 0

private lemma meas_ψq (q : ℕ) : Measurable (ψq q) :=
  (measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, residueClass (1 : ZMod q) k)).comp
    Nat.measurable_floor

private lemma meas_err (q : ℕ) : Measurable (err q) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((((meas_ψq q).comp Real.measurable_exp).div Real.measurable_exp).sub measurable_const)
    measurable_const

private lemma bound_err (q : ℕ) (x : ℝ) :
    ‖err q x‖ ≤ log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h0 := exp_pos x
  have h1 : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold err
  split
  · refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Real.norm_of_nonneg (div_nonneg (ψq_nonneg q _) h0.le)]
      exact (div_le_iff₀ h0).mpr (ψq_le _ h0.le)
    · rw [Real.norm_of_nonneg (by positivity)]
  · rw [norm_zero]
    positivity

private lemma err_zero (q : ℕ) (x : ℝ) (hx : x ≤ 0) : err q x = 0 :=
  if_neg (not_lt.mpr hx)

private lemma transform (q : ℕ) {z : ℂ} (hz : 0 < z.re) :
    LSeries (fun n => (residueClass (1 : ZMod q) n : ℂ)) (1+z) =
      (1+z) * ∫ x in Ioi (0 : ℝ),
        (↑(ψq q (exp x) / exp x) : ℂ) * Complex.exp (-z * x) := by
  have big : (fun n => ∑ k ∈ Finset.Icc 1 n, residueClass (1 : ZMod q) k)
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply Asymptotics.isBigO_of_le' (c := log 4 + 4)
    intro n
    rw [Real.rpow_one, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => residueClass_nonneg _ _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    simpa [ψq] using ψq_le q (Nat.cast_nonneg n)
  rw [LSeries_eq_mul_integral_of_nonneg _ zero_le_one (by simpa using hz) big
    (residueClass_nonneg _)]
  congr 1
  have ht : exp '' Ioi (0 : ℝ) = Ioi 1 := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.one_lt_exp_iff.mpr hx
    · intro hy
      exact ⟨log y, Real.log_pos hy, exp_log (by exact lt_trans zero_lt_one hy)⟩
  rw [← ht, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn]
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_of_pos (exp_pos _), Complex.real_smul, Complex.ofReal_div,
    ψq, Complex.ofReal_sum, Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos x).ne'),
    ← Complex.ofReal_log (exp_pos x).le, log_exp, Complex.ofReal_exp]
  rw [div_eq_mul_inv, ← Complex.exp_neg]
  rw [show (x : ℂ) * -(1 + z + 1) = -↑x + (-↑x + -z * ↑x) by ring,
    Complex.exp_add, Complex.exp_add]
  have hn := Complex.exp_ne_zero (x : ℂ)
  simp only [Complex.exp_neg]
  field_simp

private def point (a v : ℝ) : ℂ :=
  ↑(max a 0) + ↑(2 * π * v) * Complex.I

private lemma point_re (a v : ℝ) : (point a v).re = max a 0 := by
  simp [point]

/-- Writing the residue-subtracted Dirichlet series as D(s), the Laplace
transform of the error is (D(1 + z) - 1/φ(q)) / (1 + z). -/
private def boundary (q : ℕ) [NeZero q] (a v : ℝ) : ℂ :=
  (LFunctionResidueClassAux (1 : ZMod q) (1 + point a v) - (q.totient : ℂ)⁻¹) /
  (1 + point a v)

private lemma boundaryCont (q : ℕ) [NeZero q] :
    Continuous (fun p : ℝ × ℝ => boundary q p.1 p.2) := by
  have hp : Continuous (fun p : ℝ × ℝ => 1 + point p.1 p.2) := by unfold point; fun_prop
  have he (a v : ℝ) : 1 ≤ (1 + point a v).re := by simp [point_re]
  exact ((continuousOn_LFunctionResidueClassAux (1 : ZMod q) |>.comp_continuous hp
    (fun p => he _ _)).sub continuous_const).div hp fun p h => by
      have h1 := he p.1 p.2
      rw [h, Complex.zero_re] at h1
      norm_num at h1

private lemma ft_err (q : ℕ) [NeZero q] (a : ℝ) (ha : 0 < a) (v : ℝ) :
    𝓕 (damp (err q) a) v = boundary q a v := by
  let z := point a v
  have hz : 0 < z.re := by simpa [z, point_re, max_eq_left ha.le] using ha
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have h1 : 1 + z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  let A := fun x : ℝ => (↑(ψq q (exp x) / exp x) : ℂ) * Complex.exp (-z * x)
  let B := fun x : ℝ => (q.totient : ℂ)⁻¹ * Complex.exp (-z * x)
  have hi := integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  have hA : IntegrableOn A (Ioi 0) := by
    refine Integrable.bdd_mul hi (c := log 4 + 4) ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.comp
        (((meas_ψq q).comp Real.measurable_exp).div Real.measurable_exp)).aestronglyMeasurable
    · filter_upwards with x
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (ψq_nonneg q _) (exp_pos x).le)]
      exact (div_le_iff₀ (exp_pos x)).mpr (ψq_le _ (exp_pos x).le)
  have hB : IntegrableOn B (Ioi 0) := hi.const_mul _
  have eq : 𝓕 (damp (err q) a) v = (∫ x in Ioi 0, A x) - ∫ x in Ioi 0, B x := by
    rw [Real.fourier_real_eq_integral_exp_smul, ← integral_sub hA hB,
      ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : 0 < x
    · rw [indicator_of_mem (mem_Ioi.mpr hx), smul_eq_mul]
      dsimp only [damp, A, B, err, z, point]
      rw [if_pos hx, max_eq_left ha.le, Complex.ofReal_sub, Complex.ofReal_inv,
        Complex.ofReal_natCast, ← sub_mul, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [hx, damp, err]
  rw [eq]
  have aux := eqOn_LFunctionResidueClassAux (a := (1 : ZMod q)) isUnit_one
    (show 1 + z ∈ {s : ℂ | 1 < s.re} by simpa using hz)
  change _ = (LFunctionResidueClassAux (1 : ZMod q) (1 + z) - _) / (1 + z)
  dsimp only at aux
  rw [aux, transform q hz]
  unfold B A
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using hz)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, add_sub_cancel_left]
  field_simp
  ring

/-- The prime number theorem for the residue class of 1, with prime powers. -/
private lemma ψq_limit (q : ℕ) [NeZero q] :
    Tendsto (fun x => ψq q x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  obtain ⟨φ,hφ,hk,hi,h1⟩ := bump
  have hs := fun (R : ℝ) (hR : 0 < R) =>
    smooth (meas_err q) (bound_err q) (err_zero q) (F := boundary q)
      (boundaryCont q) (ft_err q) hφ hk hi hR
  have hmon : MonotoneOn (fun x => (err q x + (q.totient : ℝ)⁻¹) * exp x) (Ioi 0) := by
    intro x hx y hy hxy
    simp only [mem_Ioi] at hx hy
    simpa [err, hx, hy, (exp_pos _).ne'] using ψq_mono q (exp_le_exp.mpr hxy)
  have ht := extremal (meas_err q) (bound_err q) hmon hi h1 hs
  have he : Tendsto (err q) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [ht (-1) (Or.inr rfl) (-a) (neg_pos.mpr ha)] with x hx
      linarith
    · simpa using ht 1 (Or.inl rfl) b hb
  have hh := (he.comp Real.tendsto_log_atTop).add_const (q.totient : ℝ)⁻¹
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  simp [err, log_pos hx, exp_log (zero_lt_one.trans hx)]

private lemma psi_one (x : ℝ) : ψq 1 x = Chebyshev.psi x := by
  rw [ψq, interval_eq, Chebyshev.psi]
  apply Finset.sum_congr rfl
  intro k _
  exact indicator_of_mem (show k ∈ {n : ℕ | (n : ZMod 1) = 1} from Subsingleton.elim _ _) _

private def loss (x : ℝ) : ℝ :=
  ((⌊x⌋₊.primeCounting : ℝ) * log x - Chebyshev.theta x) / x

private lemma loss_limit : Tendsto loss atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_pos
  have ht : Tendsto (fun x => C / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hc.bound, eventually_gt_atTop 1] with x hx hx1
  have hlog := Real.log_pos hx1
  have hpos := zero_lt_one.trans hx1
  simp only [Real.norm_eq_abs, abs_of_pos (show 0 < x / log x ^ 2 by positivity)] at hx
  rw [loss, Real.norm_eq_abs, abs_div, abs_of_pos hpos, show
    (⌊x⌋₊.primeCounting : ℝ) * log x - Chebyshev.theta x =
    (⌊x⌋₊.primeCounting - Chebyshev.theta x / log x) * log x by
      rw [sub_mul, div_mul_cancel₀ _ hlog.ne'], abs_mul, abs_of_pos hlog]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx hlog.le) hpos.le).trans
    (le_of_eq (by field_simp))

private lemma prime_limit :
    Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting : ℝ) * log x / x) atTop (𝓝 1) := by
  have hp : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
    simpa [psi_one] using ψq_limit 1
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun x => C / √x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have ht' : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ht
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      refine (div_le_div_of_nonneg_right (hC x) hx.le).trans (le_of_eq ?_)
      have hs := Real.sqrt_pos.mpr hx
      field_simp
      rw [Real.sq_sqrt hx.le]
  have h := (hp.sub ht').add loss_limit
  rw [sub_zero,add_zero] at h
  exact h.congr (fun x => by unfold loss; ring)

private def hits (q i N : ℕ) :=
  (Finset.range N).filter fun j => Nat.nth Nat.Prime (i+j) ≡ 1 [MOD q]

/-- Replace each prime's log weight by the log of the cutoff. The total
extra weight is at most the same correction summed over all primes. -/
private lemma count_weight (q i N n : ℕ) (hn : n = Nat.nth Nat.Prime (i+N) - 1) :
    ((hits q i N).card : ℝ) * log n ≤
    ψq q n + ((n.primeCounting : ℝ) * log n - Chebyshev.theta n) := by
  let p := fun j => Nat.nth Nat.Prime (i+j)
  let S := (hits q i N).image p
  let a := fun k => residueClass (1 : ZMod q) k
  have hp : StrictMono p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp
    (show StrictMono (fun j : ℕ => i+j) from fun _ _ h => Nat.add_lt_add_left h _)
  have hS : S ⊆ n.primesLE := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    refine Nat.mem_primesLE.mpr ⟨?_,Nat.prime_nth_prime _⟩
    rw [hn]
    exact Nat.le_sub_one_of_lt (hp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))
  have ha : ∑ k ∈ n.primesLE, a k ≤ ψq q n := by
    rw [ψq, Nat.floor_natCast]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => residueClass_nonneg _ _)
    intro k hk
    have h := Nat.mem_primesLE.mp hk
    exact Finset.mem_Icc.mpr ⟨h.2.pos, h.1⟩
  calc
    _ = ∑ k ∈ S, (a k + (log n - log k)) := by
      have hcard : S.card = (hits q i N).card := Finset.card_image_of_injective _ hp.injective
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      have he : (p j : ZMod q) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr (Finset.mem_filter.mp hj).2
      have hak : a (p j) = log (p j) := by
        rw [show a (p j) = ArithmeticFunction.vonMangoldt (p j) from
          indicator_of_mem (show p j ∈ {k : ℕ | (k : ZMod q) = 1} from he) _]
        exact ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_nth_prime _)
      rw [hak]
      ring
    _ ≤ ∑ k ∈ n.primesLE, (a k + (log n - log k)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hS fun k hk _ => ?_
      have h := Nat.mem_primesLE.mp hk
      exact add_nonneg (residueClass_nonneg _ _) (sub_nonneg.mpr
        (Real.log_le_log (by exact_mod_cast h.2.pos) (by exact_mod_cast h.1)))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        Nat.primesLE_card_eq_primeCounting, Chebyshev.theta_eq_sum_primesLE_log]
      exact add_le_add_left ha _

private lemma freq (q : ℕ) [NeZero q] :
    ∀ᶠ x : ℝ in atTop, 8 * (q.totient : ℝ)^2 * (ψq q x / x + loss x) <
        (8 * (q.totient : ℝ) + 1) * (⌊x⌋₊.primeCounting * log x / x) := by
  have hm : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have h := ((ψq_limit q).add loss_limit).const_mul (8 * (q.totient : ℝ)^2)
  have k := prime_limit.const_mul (8 * (q.totient : ℝ) + 1)
  apply h.eventually_lt k
  rw [add_zero, mul_one, sq, ← mul_assoc, mul_assoc (8 * (q.totient : ℝ)),
    mul_inv_cancel₀ hm.ne', mul_one]
  linarith

private lemma count_bound (q : ℕ) [NeZero q] (i : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      4 * q.totient ^ 2 * (hits q i N).card ≤ (4 * q.totient + 1) * N := by
  let m := q.totient
  let cut := fun N => Nat.nth Nat.Prime (i+N) - 1
  have ht : Tendsto (fun N : ℕ => (cut N : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun b => ?_)
    filter_upwards [eventually_ge_atTop (b+1)] with N h
    have h' : i + N ≤ Nat.nth Nat.Prime (i+N) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (i+N)
    change b ≤ cut N
    unfold cut
    exact Nat.le_sub_one_of_lt (lt_of_lt_of_le (lt_of_lt_of_le h (Nat.le_add_left _ _)) h')
  filter_upwards [ht.eventually (freq q), ht.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop ((8*m+1)*i)] with N h hN hlarge
  let n := cut N
  have hn : 1 < (n : ℝ) := hN
  have hpos := zero_lt_one.trans hn
  have hlog := Real.log_pos hn
  have hnπ : n.primeCounting = i+N := by
    unfold n cut
    rw [Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq]
  change 8 * (m : ℝ)^2 * (ψq q n / n + loss n) <
      (8 * (m : ℝ) + 1) * (⌊(n : ℝ)⌋₊.primeCounting * log n / n) at h
  rw [loss, Nat.floor_natCast, ← add_div, ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right hpos] at h
  have hc := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (count_weight q i N n rfl)
    (show 0 ≤ 8 * (m : ℝ)^2 by positivity)) h
  rw [← mul_assoc, ← mul_assoc, hnπ] at hc
  have hcast : 8 * m^2 * (hits q i N).card < (8*m+1)*(i+N) := by
    exact_mod_cast (lt_of_mul_lt_mul_right hc hlog.le)
  change 4*m^2 * (hits q i N).card ≤ (4*m+1)*N
  rw [mul_add] at hcast
  nlinarith

end PrimeWalkAP
end

theorem OMA.solution : OMA.R_mo_87240_R1.H1 := by
  intro i
  let M := ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j
  have hM : 0 < M := Finset.prod_pos fun j _ => (Nat.prime_nth_prime j).pos
  let : NeZero M := ⟨hM.ne'⟩
  exact PrimeWalkAP.count_bound M i
