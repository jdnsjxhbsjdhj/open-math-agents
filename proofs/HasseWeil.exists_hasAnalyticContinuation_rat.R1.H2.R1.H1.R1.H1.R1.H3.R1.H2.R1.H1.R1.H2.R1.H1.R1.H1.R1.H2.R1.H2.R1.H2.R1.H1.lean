import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Regularised Hecke series for finite order ideal characters

Smooth the sum over ideals with a bump B supported in (0,1). For an
auxiliary ideal A coprime to the modulus, subtract the contribution of
its multiples with weight N(A). This kills the main term in each ideal
class. In fact the difference decays faster than any power at zero.

To see this, distribute B over the unit orbits of generators with a
smooth partition on the mixed space. After fixing the real signs the
weights are periodic modulo the finite conductor. Representatives for
J / AJ can be chosen in the modulus. Translation by each representative
has finite period on the weighted lattice sum, so a bound on arbitrarily
high differences gives the required bound on each first difference.

Mellin transformation gives the series multiplied by the transform of B
and the factor 1 - χ(A) N(A)^(1-s). Vary both B and A to remove zeros
of the auxiliary factors. At one, use a divided difference for the
principal character and a nontrivial character value otherwise.
-/

namespace RayContinuation

open Filter NumberField MeasureTheory Set Asymptotics
open scoped Classical Topology ContDiff nonZeroDivisors
noncomputable section

/-! ## Analytic continuation by local quotients -/

lemma ms_identity (F G : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (h : ∀ x : ℝ, 1 < x → F x = G x) : F = G := by
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (1 : ℝ)) (𝓝[≠] ((1 : ℝ) : ℂ)) := by
    apply Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    intro x hx
    change (x : ℂ) ≠ ((1 : ℝ) : ℂ)
    exact fun he => (show (1 : ℝ) < x from hx).ne' (Complex.ofReal_injective he)
  refine AnalyticOnNhd.eq_of_frequently_eq
    (hF.differentiableOn.analyticOnNhd isOpen_univ)
    (hG.differentiableOn.analyticOnNhd isOpen_univ) (ht.frequently ?_)
  have he : ∀ᶠ x : ℝ in 𝓝[>] 1, F x = G x :=
    eventually_mem_nhdsWithin.mono fun x hx => h x hx
  exact he.frequently

lemma ms_glue (S : ℝ → ℂ)
    (h : ∀ z : ℂ, ∃ F G : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ G ∧
      G z ≠ 0 ∧ ∀ x : ℝ, 1 < x → F x = G x * S x) :
    ∃ T : ℂ → ℂ, Differentiable ℂ T ∧ ∀ x : ℝ, 1 < x → T x = S x := by
  choose F G H using h
  have hF (z : ℂ) : Differentiable ℂ (F z) := (H z).1
  have hG (z : ℂ) : Differentiable ℂ (G z) := (H z).2.1
  have hn (z : ℂ) : G z z ≠ 0 := (H z).2.2.1
  have he (z : ℂ) (x : ℝ) (hx : 1 < x) : F z x = G z x * S x := (H z).2.2.2 x hx
  have hpair (w z : ℂ) : F w * G z = F z * G w := by
    refine ms_identity _ _ ((hF w).mul (hG z)) ((hF z).mul (hG w)) ?_
    intro x hx
    rw [Pi.mul_apply, Pi.mul_apply, he w x hx, he z x hx]
    ring
  refine ⟨fun z => F z z / G z z, ?_, ?_⟩
  · intro z
    refine ((hF z z).div (hG z z) (hn z)).congr_of_eventuallyEq ?_
    filter_upwards [(hG z).continuous.continuousAt.eventually_ne (hn z)] with w hw
    change F w w / G w w = F z w / G z w
    exact (div_eq_div_iff (hn w) hw).mpr (congrFun (hpair w z) w)
  · intro x hx
    change F x x / G x x = S x
    rw [he x x hx, mul_div_cancel_left₀ _ (hn x)]

lemma ms_bump (z : ℂ) :
    ∃ B : ℝ → ℂ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      tsupport B ⊆ Set.Ioo (0 : ℝ) 1 ∧ mellin B z ≠ 0 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let g := fun t : ℝ => (t : ℂ) ^ (1 - z)
  let B := fun t : ℝ => b t • g t
  have hb : tsupport b ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [b.tsupport_eq, Real.closedBall_eq_Icc]
    exact Set.Icc_subset_Ioo (by norm_num [b]) (by norm_num [b])
  have hB : ContDiff ℝ ∞ B := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    by_cases ht : t ∈ tsupport b
    · have ha : AnalyticAt ℂ (fun w : ℂ => w ^ (1 - z)) (t : ℂ) :=
        analyticAt_id.cpow analyticAt_const (Complex.ofReal_mem_slitPlane.mpr (hb ht).1)
      have hc : ContDiffAt ℝ ∞ (fun w : ℂ => w ^ (1 - z)) (t : ℂ) :=
        ha.contDiffAt.restrict_scalars ℝ
      have he : ContDiffAt ℝ ∞ ((↑) : ℝ → ℂ) t := Complex.ofRealCLM.contDiff.contDiffAt
      have hg : ContDiffAt ℝ ∞ g t := hc.comp t he
      exact b.contDiffAt.smul hg
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with x hx
      change b x = 0 at hx
      change b x • g x = 0
      rw [hx, zero_smul]
  have hk : HasCompactSupport B := b.hasCompactSupport.smul_right (f' := g)
  refine ⟨B, hB, hk, (tsupport_smul_subset_left b g).trans hb, ?_⟩
  have hi : (∫ t in Set.Ioi (0 : ℝ), b t) = ∫ t, b t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => ht (hb h).1
  have hm : mellin B z = Complex.ofReal (∫ t, b t) := by
    unfold mellin
    calc
      _ = ∫ t in Set.Ioi (0 : ℝ), (b t : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        change (t : ℂ) ^ (z - 1) * ((b t : ℂ) * (t : ℂ) ^ (1 - z)) = (b t : ℂ)
        have h0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
        rw [mul_left_comm, ← Complex.cpow_add _ _ h0, show z - 1 + (1 - z) = 0 by ring,
          Complex.cpow_zero, mul_one]
      _ = Complex.ofReal (∫ t, b t) := by rw [integral_complex_ofReal, hi]
  rw [hm]
  exact Complex.ofReal_ne_zero.mpr (b.integral_pos (μ := volume)).ne'

private lemma ms_integrable_series {ι : Type} [Countable ι] {μ : Measure ℝ}
    {F : ι → ℝ → ℂ} (hF : ∀ i, Integrable (F i) μ)
    (h : Summable (fun i => ∫ t, ‖F i t‖ ∂μ)) :
    Integrable (fun t => ∑' i, F i t) μ := by
  refine ⟨(AEMeasurable.tsum (fun i => (hF i).aemeasurable)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono (fun t =>
    enorm_tsum_le_tsum_enorm (f := fun i => F i t))) ?_
  rw [lintegral_tsum (fun i => (hF i).aestronglyMeasurable.enorm)]
  have he (i : ι) : (∫⁻ t, ‖F i t‖ₑ ∂μ) = ENNReal.ofReal (∫ t, ‖F i t‖ ∂μ) :=
    (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
  simp_rw [he]
  exact h.tsum_ofReal_lt_top

private lemma ms_norm_to_mellin (s : ℝ) (B : ℝ → ℂ) :
    ((∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s : ℂ) - 1) * B t‖ : ℝ) : ℂ) =
      mellin (fun t => (‖B t‖ : ℂ)) (s : ℂ) := by
  rw [← integral_complex_ofReal, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.ofReal_re, Complex.one_re, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht),
    Complex.ofReal_sub, Complex.ofReal_one, smul_eq_mul]

private lemma ms_scaled_norm_integral (s : ℝ) (B : ℝ → ℂ) (c : ℂ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s : ℂ) - 1) * (c * B (a * t))‖) =
      ‖c‖ * (a ^ (-s) * ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s : ℂ) - 1) * B t‖) := by
  have he (t : ℝ) :
      ‖(t : ℂ) ^ ((s : ℂ) - 1) * (c * B (a * t))‖ =
        ‖c‖ * ‖(t : ℂ) ^ ((s : ℂ) - 1) * B (a * t)‖ := by
    rw [mul_left_comm, norm_mul]
  simp_rw [he]
  rw [integral_const_mul]
  congr 1
  apply Complex.ofReal_injective
  rw [ms_norm_to_mellin s (fun t => B (a * t)), Complex.ofReal_mul,
    ms_norm_to_mellin s B, Complex.ofReal_cpow ha.le, Complex.ofReal_neg]
  exact mellin_comp_mul_left (fun t => (‖B t‖ : ℂ)) (s : ℂ) ha

lemma ms_mellin_sum {ι : Type} (q : ι → ℝ) (hq : ∀ i, 1 ≤ q i)
    (c : ι → ℂ) (hc : ∀ i, ‖c i‖ ≤ 1) (B : ℝ → ℂ) (hB : ContDiff ℝ ∞ B)
    (hbc : HasCompactSupport B) (_hbs : tsupport B ⊆ Set.Ioo (0 : ℝ) 1)
    (s : ℝ) (hs : 1 < s) (hsum : Summable (fun i => q i ^ (-s))) :
    HasMellin (fun t : ℝ => ∑' i, c i * B (q i * t)) (s : ℂ)
      (mellin B (s : ℂ) * ∑' i, c i * (((q i) ^ (-s) : ℝ) : ℂ)) := by
  have hq' (i : ι) : 0 < q i := zero_lt_one.trans_le (hq i)
  have : Countable ι := Set.countable_univ_iff.mp <|
    hsum.countable_support.mono fun i _ => (Real.rpow_pos_of_pos (hq' i) (-s)).ne'
  have hb : MellinConvergent B (s : ℂ) := by
    have hp : 0 < ((s : ℂ) - 1).re := by
      simpa only [Complex.sub_re, Complex.ofReal_re, Complex.one_re] using sub_pos.mpr hs
    let W : ℝ → ℂ := fun t => (t : ℂ) ^ ((s : ℂ) - 1)
    have hw : Continuous W := Complex.continuous_ofReal_cpow_const hp
    have hi : Integrable (W * B) (volume : Measure ℝ) :=
      (hw.mul hB.continuous).integrable_of_hasCompactSupport (hbc.mul_left (f := W))
    exact hi.integrableOn
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F : ι → ℝ → ℂ := fun i t => (t : ℂ) ^ ((s : ℂ) - 1) * (c i * B (q i * t))
  have hF : ∀ i, Integrable (F i) μ := fun i =>
    ((MellinConvergent.comp_mul_left (hq' i)).mpr hb).const_smul (c i)
  let L := ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ ((s : ℂ) - 1) * B t‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hsumF : Summable (fun i => ∫ t, ‖F i t‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _)
      ?_ (hsum.mul_right L)
    intro i
    dsimp only [F, μ]
    rw [ms_scaled_norm_integral s B (c i) (hq' i)]
    exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (hq' i).le _) hL) (hc i)
  unfold HasMellin MellinConvergent IntegrableOn mellin
  simp only [smul_eq_mul, ← tsum_mul_left]
  refine ⟨ms_integrable_series hF hsumF,
    (integral_tsum_of_summable_integral_norm hF hsumF).symm.trans ?_⟩
  refine tsum_congr fun i => ?_
  change mellin (fun t => c i • B (q i * t)) (s : ℂ) =
    mellin B (s : ℂ) * (c i * ((q i ^ (-s) : ℝ) : ℂ))
  rw [mellin_const_smul (fun t => B (q i * t)) _ (c i), mellin_comp_mul_left B _ (hq' i),
    Complex.ofReal_cpow (hq' i).le, Complex.ofReal_neg, smul_eq_mul, smul_eq_mul]
  ring

/-- Rapid decay at zero and vanishing past one suffice for an entire Mellin transform. -/
lemma ms_entire (f : ℝ → ℂ) (hc : ContinuousOn f (Ioi 0)) (ht : ∀ t : ℝ, 1 ≤ t → f t = 0)
    (hb : ∀ k : ℕ, f =O[𝓝[>] (0 : ℝ)] fun t => t ^ k) :
    Differentiable ℂ (mellin f) := by
  intro z
  obtain ⟨n, hn⟩ := exists_nat_gt (-(z.re - 1))
  refine mellin_differentiableAt_of_isBigO_rpow (a := z.re + 1) (b := z.re - 1)
    (hc.locallyIntegrableOn measurableSet_Ioi) ?_ (by linarith) ((hb n).trans ?_) (by linarith)
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t h
    rw [ht t h, norm_zero, one_mul]
    exact norm_nonneg _
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
        (show (0 : ℝ) < 1 from zero_lt_one))] with t ht hut
    have h0 : 0 < t := ht
    have h1 : t < 1 := hut
    simp only [one_mul, Real.norm_eq_abs, abs_of_pos (pow_pos h0 n),
      abs_of_pos (Real.rpow_pos_of_pos h0 (-(z.re - 1)))]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le hn.le

lemma ms_mellin_bump (B : ℝ → ℂ) (hB : ContDiff ℝ ∞ B) (hbs : tsupport B ⊆ Ioo (0 : ℝ) 1) :
    Differentiable ℂ (mellin B) := by
  apply ms_entire B hB.continuous.continuousOn
  · intro t ht
    exact image_eq_zero_of_notMem_tsupport fun h => (hbs h).2.not_ge ht
  · intro k
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hz : (0 : ℝ) ∉ tsupport B := fun h => (lt_irrefl _ (hbs h).1)
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hz).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t ht
    change B t = 0 at ht
    rw [ht, norm_zero, one_mul]
    exact norm_nonneg _

def msFactor (a : ℝ) (w z : ℂ) : ℂ := 1 - w * Complex.exp ((Real.log a : ℂ) * (1-z))

lemma ms_factor_entire (a : ℝ) (w : ℂ) : Differentiable ℂ (msFactor a w) := by
  unfold msFactor
  fun_prop

lemma ms_factor_deriv (a : ℝ) :
    deriv (msFactor a 1) 1 = (Real.log a : ℂ) := by
  have h := ((hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub
    ((((hasDerivAt_id' (1 : ℂ)).const_sub 1).const_mul (Real.log a : ℂ)).cexp.const_mul 1))
  unfold msFactor
  simpa only [sub_self, mul_zero, Complex.exp_zero, one_mul, mul_one,
    mul_neg, neg_neg, zero_sub, Pi.sub_def] using h.deriv

lemma ms_transform (f : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (w z : ℂ)
    (hf : MellinConvergent f z) :
    mellin (fun t => f t - ((a : ℂ) * w) * f (a * t)) z =
      msFactor a w z * mellin f z := by
  have h := hasMellin_const_smul ((MellinConvergent.comp_mul_left ha).mpr hf) ((a : ℂ) * w)
  have e := (hasMellin_sub hf h.1).2
  rw [h.2, mellin_comp_mul_left _ _ ha] at e
  have he : (a : ℂ) * (a : ℂ) ^ (-z) =
      Complex.exp ((Real.log a : ℂ) * (1-z)) := by
    rw [Complex.ofReal_log ha.le, ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne')]
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne'), Complex.cpow_one]
  simp only [smul_eq_mul] at e
  rw [e, msFactor, ← he]
  ring

lemma ms_continuous {ι : Type} (q : ι → ℝ) (hq : ∀ i, 1 ≤ q i)
    (hf : ∀ r : ℝ, {i | q i ≤ r}.Finite) (c : ι → ℂ) (B : ℝ → ℂ)
    (hB : Continuous B) (hbs : tsupport B ⊆ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t : ℝ => ∑' i, c i * B (q i * t)) (Ioi 0) ∧
      ∀ t : ℝ, 1 ≤ t → (∑' i, c i * B (q i * t)) = 0 := by
  have hz (i : ι) (t : ℝ) (h : 1 ≤ q i * t) : c i * B (q i * t) = 0 := by
    have hn : q i * t ∉ tsupport B := fun he => (not_lt_of_ge h) (hbs he).2
    rw [image_eq_zero_of_notMem_tsupport hn, mul_zero]
  constructor
  · intro x hx
    change 0 < x at hx
    let S := (hf (1 / (x / 2))).toFinset
    have hcont : Continuous (fun t : ℝ => ∑ i ∈ S, c i * B (q i * t)) := by
      refine continuous_finsetSum S fun i _ => ?_
      exact continuous_const.mul (hB.comp (continuous_const.mul continuous_id))
    refine (hcont.continuousAt.congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds (half_lt_self hx)] with t ht
    refine tsum_eq_sum (s := S) fun i hi => hz i t ?_
    have hqi : 1 / (x / 2) < q i := by
      exact lt_of_not_ge fun hle => hi ((hf (1 / (x / 2))).mem_toFinset.mpr hle)
    exact ((div_lt_iff₀ (half_pos hx)).mp hqi).le.trans
      (mul_le_mul_of_nonneg_left (le_of_lt ht) (zero_le_one.trans (hq i)))
  · intro t ht
    have hzero (i : ι) := hz i t (one_le_mul_of_one_le_of_one_le (hq i) ht)
    simp only [hzero, tsum_zero]

lemma ms_absfinite (K : Type) [Field K] [NumberField K] (r : ℝ) :
    {i : (Ideal (𝓞 K))⁰ | (Ideal.absNorm i.1 : ℝ) ≤ r}.Finite := by
  refine (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌊r⌋₊).subset ?_
  intro i hi
  exact Nat.le_floor (show (Ideal.absNorm i.1 : ℝ) ≤ r from hi)

lemma ms_choose_exp (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (z : ℂ) (hz : z ≠ 1) :
    ∃ k : ℕ, 0 < k ∧
      Complex.exp ((Real.log (((1+k*m)^d : ℕ) : ℝ) : ℂ) * (1-z)) ≠ 1 := by
  by_contra! hall
  let a (k : ℕ) := 1 + (k : ℝ) * m
  let w : ℂ := (d : ℂ) * (1 - z)
  have hw : w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (sub_ne_zero.mpr hz.symm)
  have he (k : ℕ) (hk : 0 < k) : Complex.exp ((Real.log (a k) : ℂ) * w) = 1 := by
    have h := hall k hk
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Real.log_pow,
      Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm (d : ℂ), mul_assoc] at h
    exact h
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_left atTop (1 : ℝ)
      (tendsto_natCast_atTop_atTop.atTop_mul_const hm')
  let q (k : ℕ) := Real.log (a k + m) - Real.log (a k)
  have hq : Tendsto q atTop (𝓝 0) := (Real.tendsto_log_comp_add_sub_log m).comp ha
  have hi : Tendsto (fun k => q k * w.im) atTop (𝓝 0) := by
    simpa only [zero_mul] using hq.mul_const w.im
  obtain ⟨k, hk, hlo, hhi⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hi.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos))).exists
  have hsucc : a (k + 1) = a k + m := by
    simp only [a, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
  have hone : Complex.exp ((q k : ℂ) * w) = 1 := by
    unfold q
    rw [← hsucc, Complex.ofReal_sub, sub_mul, Complex.exp_sub, he (k + 1) (Nat.succ_pos _),
      he k hk, div_one]
  have hpos : 0 < q k := sub_pos.mpr
    (Real.log_lt_log (by unfold a; positivity) (lt_add_of_pos_right _ hm'))
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') hw
  rw [← Complex.log_exp (x := (q k : ℂ) * w) (by rw [Complex.im_ofReal_mul]; exact hlo)
    (by rw [Complex.im_ofReal_mul]; exact hhi.le), hone, Complex.log_one]

lemma ms_choose (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)) (hf : f ≠ ⊥)
    (χ : Ideal (𝓞 K) → ℂ) (hz : ∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0)
    (hr : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f →
      (∀ τ : K →+* ℝ, 0 < τ (α : K)) → χ (Ideal.span {α}) = 1) (z : ℂ) :
    ∃ I : (Ideal (𝓞 K))⁰, 1 < (Ideal.absNorm I.1 : ℝ) ∧ IsCoprime I.1 f ∧ χ I.1 = 1 ∧
      (z ≠ 1 → Complex.exp ((Real.log (Ideal.absNorm I.1 : ℝ) : ℂ) * (1-z)) ≠ 1) := by
  have hm : 0 < Ideal.absNorm f :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hf)
  let d := Module.finrank ℤ (𝓞 K)
  have hd : 0 < d := by
    unfold d
    rw [RingOfIntegers.rank]
    exact Module.finrank_pos
  obtain ⟨k, hk, he⟩ : ∃ k : ℕ, 0 < k ∧
      (z ≠ 1 → Complex.exp ((Real.log (((1 + k * Ideal.absNorm f) ^ d : ℕ) : ℝ) : ℂ) *
        (1-z)) ≠ 1) := by
    by_cases h : z = 1
    · exact ⟨1, Nat.one_pos, fun hn => (hn h).elim⟩
    obtain ⟨k, hk, he⟩ := ms_choose_exp (Ideal.absNorm f) d hm hd z h
    exact ⟨k, hk, fun _ => he⟩
  let n := 1 + k * Ideal.absNorm f
  have hn : 1 < n := lt_add_of_pos_right 1 (Nat.mul_pos hk hm)
  have hn₀ : 0 < n := Nat.one_pos.trans hn
  let J : Ideal (𝓞 K) := Ideal.span {(n : 𝓞 K)}
  have hJ : Ideal.absNorm J = n ^ d := Ideal.absNorm_span_natCast (S := 𝓞 K) n
  have hJ₁ : 1 < Ideal.absNorm J := by
    rw [hJ]
    exact one_lt_pow₀ hn hd.ne'
  have hJ₀ : J ∈ (Ideal (𝓞 K))⁰ :=
    Ideal.absNorm_pos_iff_mem_nonZeroDivisors.mp (Nat.one_pos.trans hJ₁)
  have hχ : χ J = 1 := by
    refine hr (n : 𝓞 K) (Nat.cast_ne_zero.mpr hn₀.ne') ?_ ?_
    · unfold n
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, add_sub_cancel_left]
      exact f.mul_mem_left _ f.absNorm_mem
    · intro τ
      rw [RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast]
      exact Nat.cast_pos.mpr hn₀
  refine ⟨⟨J, hJ₀⟩, ?_, ?_, hχ, ?_⟩
  · change 1 < (Ideal.absNorm J : ℝ)
    exact_mod_cast hJ₁
  · by_contra hc
    exact one_ne_zero (hχ.symm.trans (hz J hc))
  · change z ≠ 1 → Complex.exp ((Real.log (Ideal.absNorm J : ℝ) : ℂ) * (1-z)) ≠ 1
    rw [hJ]
    exact he

section MellinSeries
variable {ι : Type} (q : ι → ℝ) (c : ι → ℂ)

def msSum (B : ℝ → ℂ) (t : ℝ) : ℂ := ∑' i, c i * B (q i * t)

def msDelta (j : ι) (B : ℝ → ℂ) (t : ℝ) : ℂ :=
  msSum q c B t - ((q j : ℂ) * c j) * msSum q c B (q j * t)

def msL (s : ℝ) : ℂ := ∑' i, c i * (((q i) ^ (-s) : ℝ) : ℂ)

def msRapid : Prop :=
  ∀ j : ι, c j ≠ 0 → ∀ B : ℝ → ℂ, ContDiff ℝ ∞ B → HasCompactSupport B →
    tsupport B ⊆ Ioo (0 : ℝ) 1 → ∀ k : ℕ, msDelta q c j B =O[𝓝[>] (0 : ℝ)] fun t => t ^ k

variable (hq : ∀ i, 1 ≤ q i) (hf : ∀ r : ℝ, {i | q i ≤ r}.Finite)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hsum : ∀ s : ℝ, 1 < s → Summable (fun i => q i ^ (-s)))
    (hr : msRapid q c)

include hq hf hc hsum hr in
lemma ms_pair (j : ι) (hj : c j ≠ 0) (z : ℂ) :
    ∃ F B : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ B ∧ B z ≠ 0 ∧
      ∀ s : ℝ, 1 < s → F s = B s * msFactor (q j) (c j) s * msL q c s := by
  obtain ⟨B, hb, hbc, hbs, hn⟩ := ms_bump z
  have ha := zero_lt_one.trans_le (hq j)
  refine ⟨mellin (msDelta q c j B), mellin B, ?_, ms_mellin_bump B hb hbs, hn, ?_⟩
  · obtain ⟨hcont, htop⟩ := ms_continuous q hq hf c B hb.continuous hbs
    change ContinuousOn (msSum q c B) (Ioi 0) at hcont
    change ∀ t : ℝ, 1 ≤ t → msSum q c B t = 0 at htop
    refine ms_entire _ ?_ ?_ (hr j hj B hb hbc hbs)
    · exact hcont.sub (continuousOn_const.mul
        (hcont.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => mul_pos ha ht)))
    · intro t ht
      rw [msDelta, htop t ht, htop _ (one_le_mul_of_one_le_of_one_le (hq j) ht), mul_zero, sub_zero]
  · intro s hs
    have hm := ms_mellin_sum q hq c hc B hb hbc hbs s hs (hsum s hs)
    change HasMellin (msSum q c B) (s : ℂ) (mellin B s * msL q c s) at hm
    unfold msDelta
    rw [ms_transform _ _ ha _ _ hm.1, hm.2]
    ring
end MellinSeries

/-- The normalising factor has a removable zero at one. At any other
point choose a new dilation to avoid its discrete set of zeros. -/
lemma ms_regular {ι : Type} (q : ι → ℝ) (c : ι → ℂ)
    (hq : ∀ i, 1 ≤ q i) (hf : ∀ r : ℝ, {i | q i ≤ r}.Finite)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hsum : ∀ s : ℝ, 1 < s → Summable (fun i => q i ^ (-s)))
    (hr : msRapid q c)
    (hch : ∀ z : ℂ, ∃ j, 1 < q j ∧ c j = 1 ∧
      (z ≠ 1 → Complex.exp ((Real.log (q j) : ℂ) * (1-z)) ≠ 1)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ((∃ j, c j ≠ 0 ∧ c j ≠ 1) → F 1 = 0) ∧
      ∀ s : ℝ, 1 < s → F s = ((s : ℂ) - 1) * msL q c s := by
  let S (s : ℝ) := ((s : ℂ) - 1) * msL q c s
  have hloc (z : ℂ) : ∃ F G : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ G ∧
      G z ≠ 0 ∧ ∀ s : ℝ, 1 < s → F s = G s * S s := by
    obtain ⟨j, hj, he, hz⟩ := hch z
    obtain ⟨F, B, hF, hB, hn, h⟩ := ms_pair q c hq hf hc hsum hr j (he ▸ one_ne_zero) z
    rw [he] at h
    let g := msFactor (q j) 1
    have hg : Differentiable ℂ g := ms_factor_entire _ _
    have hd : Differentiable ℂ (dslope g 1) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hg.differentiableOn)
    refine ⟨F, fun w => B w * dslope g 1 w, hF, hB.mul hd, mul_ne_zero hn ?_, ?_⟩
    · by_cases hz1 : z = 1
      · rw [hz1, dslope_same, ms_factor_deriv]
        exact Complex.ofReal_ne_zero.mpr (Real.log_pos hj).ne'
      · intro heq
        have ht := sub_smul_dslope g 1 z
        rw [heq, smul_zero] at ht
        apply hz hz1
        exact Eq.symm (sub_eq_zero.mp (by simpa [g, msFactor] using ht.symm))
    · intro s hs
      have ht := sub_smul_dslope g 1 (s : ℂ)
      rw [smul_eq_mul, show g 1 = 0 by simp [g, msFactor], sub_zero] at ht
      rw [h s hs]
      change B s * g s * msL q c s = B s * dslope g 1 s * (((s : ℂ) - 1) * msL q c s)
      rw [← ht]
      ring
  obtain ⟨T, hT, ht⟩ := ms_glue S hloc
  refine ⟨T, hT, ?_, ht⟩
  rintro ⟨j, hj, hj'⟩
  obtain ⟨F, B, hF, hB, hn, h⟩ := ms_pair q c hq hf hc hsum hr j hj 1
  have he := ms_identity (fun w => B w * msFactor (q j) (c j) w * T w) (fun w => (w - 1) * F w)
    ((hB.mul (ms_factor_entire _ _)).mul hT) ((differentiable_id.sub_const 1).mul hF) (by
      intro s hs
      rw [h s hs, ht s hs]
      unfold S
      ring)
  have h1 := congrFun he 1
  simp only [msFactor, sub_self, mul_zero, Complex.exp_zero, mul_one, zero_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hn (sub_ne_zero.mpr (Ne.symm hj')))

/-! ## Differences of weighted lattice sums -/

private def smDiff {V : Type} [NormedAddCommGroup V] {E : Type} [NormedAddCommGroup E]
    (v : V) (f : V → E) : V → E := fun x => f (x + v) - f x

private lemma sm_diff_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E)
    (hf : Differentiable ℝ f) (v : V) (n : ℕ) (x : V) :
    HasFDerivAt ((smDiff v)^[n] f) (((smDiff v)^[n] (fderiv ℝ f)) x) x := by
  induction n generalizing x with
  | zero => exact (hf x).hasFDerivAt
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ht := (hasFDerivAt_comp_add_right (x := x) v).mpr (ih (x + v))
    exact ht.sub (ih x)

/-- Each further difference contributes a factor of the step length, by
the mean value inequality applied to the preceding difference. -/
lemma sm_diff_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v x : V, ‖((smDiff v)^[n] f) x‖ ≤ C * ‖v‖ ^ n := by
  induction n generalizing E with
  | zero =>
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun _ x => ?_⟩
    rw [pow_zero, mul_one]
    exact hC x
  | succ n ih =>
    obtain ⟨hd, hs⟩ := contDiff_infty_iff_fderiv.mp hf
    obtain ⟨C, hC, hb⟩ := ih (E := V →L[ℝ] E) (fderiv ℝ f) hs (hc.fderiv ℝ)
    refine ⟨C, hC, fun v x => ?_⟩
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (s := Set.univ) (f := (smDiff v)^[n] f)
      (f' := (smDiff v)^[n] (fderiv ℝ f)) (C := C * ‖v‖ ^ n)
      (fun z _ => (sm_diff_deriv f hd v n z).hasFDerivWithinAt)
      (fun z _ => hb v z) convex_univ (Set.mem_univ x) (Set.mem_univ (x + v))
    rw [add_sub_cancel_left, mul_assoc, ← pow_succ] at h
    rw [Function.iterate_succ_apply']
    exact h

lemma ms_diff_support {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℂ) (hc : HasCompactSupport f) (b : V) (r n : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ x : V,
      ((smDiff (u • b))^[n] f) (u • (x + r • b)) ≠ 0 → u * (1 + ‖x‖) ≤ R := by
  induction n generalizing r with
  | zero =>
    have hcompact : IsCompact (tsupport f) := hc
    obtain ⟨M, hM, hb⟩ := hcompact.isBounded.exists_pos_norm_le
    refine ⟨1 + (M + ‖r • b‖), by positivity, ?_⟩
    intro u hu hu1 x hn
    change f (u • (x + r • b)) ≠ 0 at hn
    have hmem : u • (x + r • b) ∈ tsupport f := subset_tsupport f hn
    have hshift : ‖u • (r • b)‖ ≤ ‖r • b‖ := by
      rw [norm_smul, Real.norm_of_nonneg hu.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hu1
    have htri := norm_sub_le (u • (x + r • b)) (u • (r • b))
    rw [← smul_sub, add_sub_cancel_right] at htri
    have hx := htri.trans (add_le_add (hb _ hmem) hshift)
    rw [norm_smul, Real.norm_of_nonneg hu.le] at hx
    rw [mul_add, mul_one]
    exact add_le_add hu1 hx
  | succ n ih =>
    obtain ⟨R, hR, h0⟩ := ih r
    obtain ⟨S, _, h1⟩ := ih (r + 1)
    refine ⟨max R S, hR.trans_le (le_max_left R S), ?_⟩
    intro u hu hu1 x hn
    rw [Function.iterate_succ_apply'] at hn
    let g := (smDiff (u • b))^[n] f
    change g (u • (x + r • b) + u • b) - g (u • (x + r • b)) ≠ 0 at hn
    by_cases h : g (u • (x + r • b)) = 0
    · rw [h, sub_zero] at hn
      have h' : g (u • (x + (r + 1) • b)) ≠ 0 := by
        rw [add_smul, one_smul, ← add_assoc, smul_add]
        exact hn
      exact (h1 u hu hu1 x h').trans (le_max_right _ _)
    · exact (h0 u hu hu1 x h).trans (le_max_left _ _)

def msStep (T : ℕ → ℝ → ℂ) : ℕ → ℝ → ℂ := fun r t => T (r + 1) t - T r t

private lemma ms_period_step (T : ℕ → ℝ → ℂ) (N : ℕ) (hN : 0 < N)
    (hp : ∀ r, T (r + N) = T r) (k : ℕ)
    (h : ∀ r, msStep (msStep T) r =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k)) (r : ℕ) :
    msStep T r =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  have ha (m : ℕ) :
      (fun t => msStep T (r + m) t - msStep T r t) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) ∧
      (fun t => (m : ℂ) * msStep T r t - (T (r + m) t - T r t))
        =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) := by
    induction m with
    | zero =>
      simp only [Nat.add_zero, Nat.cast_zero, zero_mul, sub_self]
      exact ⟨isBigO_zero _ _, isBigO_zero _ _⟩
    | succ m ih =>
      constructor
      · refine ((h (r + m)).add ih.1).congr_left ?_
        intro t
        change msStep T (r + m + 1) t - msStep T (r + m) t +
            (msStep T (r + m) t - msStep T r t) = msStep T (r + m + 1) t - msStep T r t
        ring
      · refine (ih.2.sub ih.1).congr_left ?_
        intro t
        change (m : ℂ) * msStep T r t - (T (r + m) t - T r t) -
            (T (r + m + 1) t - T (r + m) t - msStep T r t) =
          (m.succ : ℂ) * msStep T r t - (T (r + m + 1) t - T r t)
        rw [Nat.cast_succ]
        ring
  have hfull := (ha N).2
  simp only [hp r, sub_self, sub_zero] at hfull
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact (isBigO_const_mul_left_iff (f := msStep T r) hn).mp hfull

lemma ms_period (T : ℕ → ℝ → ℂ) (N : ℕ) (hN : 0 < N)
    (hp : ∀ r, T (r + N) = T r) (k n : ℕ)
    (h : ∀ r, (msStep^[n + 1] T) r =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k)) :
    (fun t => T 1 t - T 0 t) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  suffices hs : ∀ r, msStep T r =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) from hs 0
  induction n generalizing T with
  | zero => exact h
  | succ n ih =>
    have hp' : ∀ r, msStep T (r + N) = msStep T r := by
      intro r
      funext t
      change T (r + N + 1) t - T (r + N) t = T (r + 1) t - T r t
      rw [show r + N + 1 = r + 1 + N by omega, hp (r + 1), hp r]
    exact ms_period_step T N hN hp k (ih (msStep T) hp' h)

lemma ms_scale (d : ℕ) (hd : 0 < d) (a : ℝ) (ha : 0 < a) (T : ℝ → ℂ)
    (h : ∀ k : ℕ, T =O[𝓝[>] (0 : ℝ)] (fun u : ℝ => u ^ k)) (k : ℕ) :
    (fun t : ℝ => T ((t / a) ^ ((d : ℝ)⁻¹))) =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ k) := by
  have hd' : 0 < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hd)
  have hdiv : Tendsto (fun t : ℝ => t / a) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_div] using ht.div_const a
  have hu : Tendsto (fun t : ℝ => (t / a) ^ ((d : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hdiv.rpow_const_nhds_zero hd', ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos (div_pos (show 0 < t from ht) ha) _
  refine ((h (d * k)).comp_tendsto hu).trans ?_
  refine (isBigO_const_mul_self (a ^ k)⁻¹ (fun t : ℝ => t ^ k) _).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change (a ^ k)⁻¹ * t ^ k = ((t / a) ^ ((d : ℝ)⁻¹)) ^ (d * k)
  rw [pow_mul, Real.rpow_inv_natCast_pow (div_pos (show 0 < t from ht) ha).le hd.ne',
    div_pow, div_eq_mul_inv, mul_comm]

section Lattice
variable {A V : Type} [AddCommGroup A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : A →+ V) (w : A → ℂ) (a : A) (f : V → ℂ)

def msTranslate (r : ℕ) (u : ℝ) : ℂ :=
  ∑' x, w x * f (u • (e x + r • e a))

lemma ms_translate_period (N : ℕ) (hw : ∀ x, w (x + N • a) = w x) (r : ℕ) :
    msTranslate e w a f (r+N) = msTranslate e w a f r := by
  funext u
  unfold msTranslate
  conv_rhs => rw [← (Equiv.addRight (N • a)).tsum_eq]
  apply tsum_congr
  intro x
  simp only [Equiv.coe_addRight, hw x, map_add, map_nsmul, add_smul]
  rw [add_comm (r • e a), add_assoc]

lemma ms_lattice_sum (he : ∀ R : ℝ, {x | ‖e x‖ ≤ R}.Finite) (hc : HasCompactSupport f)
    (b : V) (u : ℝ) (hu : 0 < u) :
    Summable (fun x => w x * f (u • (e x + b))) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : V) |>.mp hc.isCompact.isBounded
  refine summable_of_ne_finset_zero (s := (he (R/u + ‖b‖)).toFinset) ?_
  intro x hx
  refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport ?_)
  intro ht
  apply hx
  apply (he (R/u + ‖b‖)).mem_toFinset.mpr
  change ‖e x‖ ≤ R/u + ‖b‖
  have hb := Metric.mem_closedBall.mp (hR ht)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hu.le] at hb
  have hh := (le_div_iff₀' hu).mpr hb
  calc
    _ = ‖e x + b - b‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖e x + b‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ _ := by gcongr

lemma ms_iterate_eq (he : ∀ R : ℝ, {x | ‖e x‖ ≤ R}.Finite) (hc : HasCompactSupport f)
    (u : ℝ) (hu : 0 < u) (n r : ℕ) :
    HasSum (fun x => w x * ((smDiff (u • e a))^[n] f) (u • (e x + r • e a)))
      ((msStep^[n] (msTranslate e w a f)) r u) := by
  induction n generalizing r with
  | zero => exact (ms_lattice_sum e w f he hc (r • e a) u hu).hasSum
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ((ih (r+1)).sub (ih r)).congr_fun ?_
    intro x
    simp only [smDiff, mul_sub, add_smul, one_smul, ← add_assoc, smul_add]

private lemma ms_scalar_bound (u b y C R : ℝ) (k d : ℕ) (hu : 0 < u) (hu' : u ≤ 1)
    (hb : 0 ≤ b) (hy : 0 < y) (hc : 0 ≤ C) (hr : u * y ≤ R) :
    C * (u*b) ^ (k+d+1) ≤ (C * b ^ (k+d+1) * R^d) * u^k * y⁻¹^d := by
  have h := (le_div_iff₀ hy).mpr hr
  rw [div_eq_mul_inv] at h
  calc
    _ = C * b^(k+d+1) * u^k * u^d * u := by rw [mul_pow, pow_succ u, pow_add u]; ring
    _ ≤ C * b^(k+d+1) * u^k * u^d := mul_le_of_le_one_right (by positivity) hu'
    _ ≤ C * b^(k+d+1) * u^k * (R*y⁻¹)^d := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- A translation of finite order on a weighted lattice has rapidly
decaying discrepancy. Bound high differences term by term and then use
periodicity to descend to a first difference. -/
lemma ms_lattice (he : ∀ R : ℝ, {x | ‖e x‖ ≤ R}.Finite)
    (hd : ∃ d : ℕ, Summable (fun x => (1 + ‖e x‖)⁻¹ ^ d))
    (hw : ∀ x, ‖w x‖ ≤ 1) (N : ℕ) (hN : 0 < N) (hp : ∀ x, w (x + N • a) = w x)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    (fun u => msTranslate e w a f 1 u - msTranslate e w a f 0 u)
      =O[𝓝[>] (0 : ℝ)] fun u => u ^ k := by
  obtain ⟨d, hd⟩ := hd
  refine ms_period _ N hN (ms_translate_period e w a f N hp) k (k+d) ?_
  intro r
  let n := k+d+1
  obtain ⟨R, hR, hcut⟩ := ms_diff_support f hc (e a) r n
  obtain ⟨C, hC, hbd⟩ := sm_diff_bound f hf hc n
  let M := C * ‖e a‖ ^ n * R ^ d
  let W := fun x => (1 + ‖e x‖)⁻¹ ^ d
  refine Asymptotics.IsBigO.of_bound (M * ∑' x, W x) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with u hu hu'
  have h0 : 0 < u := hu
  have h1 : u < 1 := hu'
  let D := fun x => ((smDiff (u • e a))^[n] f) (u • (e x + r • e a))
  have hb (x : A) : ‖w x * D x‖ ≤ M * u^k * W x := by
    by_cases hx : D x = 0
    · rw [hx, mul_zero, norm_zero]
      unfold M W
      positivity
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hw x)).trans ?_
    have h := hbd (u • e a) (u • (e x + r • e a))
    rw [norm_smul, Real.norm_of_nonneg h0.le] at h
    exact h.trans (ms_scalar_bound u ‖e a‖ (1 + ‖e x‖) C R k d h0 h1.le
      (norm_nonneg _) (by positivity) hC (hcut u h0 h1.le (e x) hx))
  have ht := ms_iterate_eq e w a f he hc u h0 n r
  have hs := ht.summable.norm
  rw [← ht.tsum_eq, Real.norm_of_nonneg (pow_nonneg h0.le k)]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb (hd.mul_left (M * u^k))).trans ?_)
  rw [tsum_mul_left]
  change M * u^k * (∑' x, W x) ≤ _
  exact le_of_eq (by ring)

end Lattice

/-! ## The lattice of integers and its ideal cosets -/

private lemma ms_inv_shift {E : Type} [NormedAddCommGroup E]
    (n : ℕ) (h : Summable (fun x : E => ‖x‖⁻¹ ^ n)) :
    Summable (fun x : E => (1 + ‖x‖)⁻¹ ^ n) := by
  refine Summable.of_norm_bounded_eventually h ?_
  filter_upwards [eventually_cofinite_ne (0 : E)] with x hx
  rw [Real.norm_of_nonneg (show 0 ≤ (1 + ‖x‖)⁻¹ ^ n by positivity)]
  exact pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (norm_pos_iff.mpr hx) (le_add_of_nonneg_left zero_le_one)) n

private lemma ms_discrete_sum {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    (g : A → E) (hg : ∀ a, g a ∈ L) (hi : Function.Injective g) :
    ∃ d : ℕ, Summable (fun a : A => (1 + ‖g a‖)⁻¹ ^ d) := by
  let f (a : A) : L := ⟨g a, hg a⟩
  have hf : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  obtain ⟨n, hn⟩ := exists_nat_gt (Module.finrank ℤ L)
  have hs := ms_inv_shift n (ZLattice.summable_norm_pow_inv L n hn)
  refine ⟨n, ?_⟩
  exact (hs.comp_injective hf).congr fun a => rfl

lemma ms_int_sum (K : Type) [Field K] [NumberField K] :
    ∃ d : ℕ, Summable (fun a : 𝓞 K => (1 + ‖mixedEmbedding K (a : K)‖)⁻¹ ^ d) := by
  refine ms_discrete_sum (mixedEmbedding.integerLattice K)
    (fun a : 𝓞 K => mixedEmbedding K (a : K)) (fun a => ⟨a, rfl⟩) ?_
  exact (mixedEmbedding_injective K).comp RingOfIntegers.coe_injective

lemma ms_int_finite (K : Type) [Field K] [NumberField K] (R : ℝ) :
    {a : 𝓞 K | ‖mixedEmbedding K (a : K)‖ ≤ R}.Finite := by
  obtain ⟨d, hd⟩ := ms_int_sum K
  have ht : 0 < (1 + |R|)⁻¹ ^ d := by positivity
  refine (eventually_cofinite.mp (hd.tendsto_cofinite_zero.eventually_lt_const ht)).subset ?_
  intro a ha
  change ‖mixedEmbedding K (a : K)‖ ≤ R at ha
  change ¬ (1 + ‖mixedEmbedding K (a : K)‖)⁻¹ ^ d < (1 + |R|)⁻¹ ^ d
  exact not_lt.mpr (pow_le_pow_left₀ (by positivity)
    (inv_anti₀ (by positivity) (add_le_add le_rfl (ha.trans (le_abs_self R)))) d)

lemma ms_reps (K : Type) [Field K] [NumberField K] (A J f : Ideal (𝓞 K))
    (hA : A ≠ 0) (hJ : J ≠ 0) (ha : IsCoprime A f) :
    ∃ S : Finset (𝓞 K), S.card = Ideal.absNorm A ∧ (∀ a ∈ S, a ∈ J ∧ a ∈ f) ∧
      ∀ x ∈ J, ∃! a, a ∈ S ∧ x - a ∈ A * J := by
  let q := (Ideal.Quotient.mk (A * J)).toAddMonoidHom
  let C := J.toAddSubgroup.map q
  have hq (x y : 𝓞 K) : q x = q y ↔ x - y ∈ A * J :=
    Ideal.Quotient.eq (I := A * J) (x := x) (y := y)
  have hker : q.ker = (A * J).toAddSubgroup := by
    ext x
    change Ideal.Quotient.mk (A * J) x = 0 ↔ x ∈ A * J
    exact Ideal.Quotient.eq_zero_iff_mem
  have hle : (A * J).toAddSubgroup ≤ J.toAddSubgroup := by
    intro x hx
    exact Ideal.mul_le_right (I := A) (J := J) hx
  have hn (I : Ideal (𝓞 K)) (hi : I ≠ 0) : Ideal.absNorm I ≠ 0 := by
    rw [Ideal.zero_eq_bot] at hi
    exact Ideal.absNorm_eq_zero_iff.not.mpr hi
  have hc : Nat.card C = Ideal.absNorm A := by
    apply mul_right_cancel₀ (hn J hJ)
    change Nat.card (J.toAddSubgroup.map q) * J.toAddSubgroup.index =
      Ideal.absNorm A * Ideal.absNorm J
    rw [← AddSubgroup.relIndex_ker, hker, AddSubgroup.relIndex_mul_index hle,
      ← Ideal.absNorm_eq_index, map_mul]
  let : Finite C := Nat.finite_of_card_ne_zero (by rw [hc]; exact hn A hA)
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨a, haA, b, hbf, hab⟩ := ha.exists
  have hs : ∀ c : C, ∃ y : 𝓞 K, y ∈ J ∧ y ∈ f ∧ q y = c.val := by
    intro c
    obtain ⟨x, hx, hxq⟩ := AddSubgroup.mem_map.mp c.property
    change x ∈ J at hx
    refine ⟨b * x, J.mul_mem_left b hx, Ideal.mul_mem_right x f hbf, ?_⟩
    have he : q x = q (b * x) := by
      rw [hq, show x - b * x = a * x by
        rw [← one_sub_mul, ← hab, add_sub_cancel_right]]
      exact Ideal.mul_mem_mul haA hx
    exact he.symm.trans hxq
  choose r hr using hs
  have hinj : Function.Injective r := by
    intro c d h
    apply Subtype.ext
    exact (hr c).2.2.symm.trans ((congrArg q h).trans (hr d).2.2)
  refine ⟨Finset.univ.image r, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hc
  · intro y hy
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨(hr c).1, (hr c).2.1⟩
  · intro x hx
    let c : C := ⟨q x, AddSubgroup.mem_map.mpr ⟨x, hx, rfl⟩⟩
    refine ⟨r c, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ c),
      (hq x (r c)).mp (hr c).2.2.symm⟩, ?_⟩
    rintro y ⟨hy, hxy⟩
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy
    apply congrArg r
    exact Subtype.ext ((hr d).2.2.symm.trans ((hq x (r d)).mpr hxy).symm)

section IdealLattice
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

def msEmb (K : Type) [Field K] : 𝓞 K →+ mixedSpace K :=
  ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom

def msTile (J : Ideal (𝓞 K)) (W : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ) (u : ℝ) : ℂ :=
  ∑' x : 𝓞 K, (if x ∈ J then W x else 0) * Φ (u • mixedEmbedding K (x : K))

lemma ms_tile_summable (w : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ)
    (hc : HasCompactSupport Φ) (u : ℝ) (hu : 0 < u) :
    Summable (fun x : 𝓞 K => w x * Φ (u • mixedEmbedding K (x : K))) := by
  have h := ms_lattice_sum (msEmb K) w Φ (ms_int_finite K) hc 0 u hu
  simp only [add_zero] at h
  exact h

omit [NumberField K] in
lemma ms_multiples (A J : Ideal (𝓞 K)) (a x : 𝓞 K) (ha : a ∈ A*J) :
    x + a ∈ A*J ↔ x ∈ A*J := by
  refine ⟨fun h => ?_, fun h => (A*J).add_mem h ha⟩
  simpa using (A*J).sub_mem h ha

lemma ms_shift_tile (A J f : Ideal (𝓞 K)) (W : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ)
    (hp : ∀ x a, a ∈ f → W (x+a) = W x) (a : 𝓞 K) (ha : a ∈ f) (u : ℝ) :
    msTranslate (msEmb K) (fun x => if x ∈ A*J then W x else 0) a Φ 1 u =
      ∑' x : 𝓞 K, (if x-a ∈ A*J then W x else 0) * Φ (u • mixedEmbedding K (x : K)) := by
  unfold msTranslate
  conv_rhs => rw [← (Equiv.addRight a).tsum_eq]
  apply tsum_congr
  intro x
  simp only [Equiv.coe_addRight, add_sub_cancel_right, hp x a ha, one_smul]
  rw [← map_add]
  rfl

lemma ms_tile_sum (A J f : Ideal (𝓞 K)) (W : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ)
    (hc : HasCompactSupport Φ) (hp : ∀ x a, a ∈ f → W (x+a) = W x)
    (S : Finset (𝓞 K)) (ha : ∀ a ∈ S, a ∈ J ∧ a ∈ f)
    (hr : ∀ x ∈ J, ∃! a, a ∈ S ∧ x - a ∈ A * J)
    (u : ℝ) (hu : 0 < u) :
    (∑ a ∈ S, msTranslate (msEmb K) (fun x => if x ∈ A*J then W x else 0) a Φ 1 u) =
      msTile J W Φ u := by
  let H (a x : 𝓞 K) := (if x-a ∈ A*J then W x else 0) * Φ (u • mixedEmbedding K (x : K))
  have ht (a : 𝓞 K) (_ : a ∈ S) : Summable (H a) :=
    ms_tile_summable _ Φ hc u hu
  refine (Finset.sum_congr rfl (fun a h => ms_shift_tile A J f W Φ hp a (ha a h).2 u)).trans ?_
  rw [← Summable.tsum_finsetSum ht]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ J
  · obtain ⟨a, ⟨ha', hxa⟩, huniq⟩ := hr x hx
    rw [Finset.sum_eq_single_of_mem a ha']
    · simp [H, hx, hxa]
    · intro b hb hba
      have hn : x - b ∉ A*J := fun h => hba (huniq b ⟨hb,h⟩)
      simp [H, hn]
  · rw [if_neg hx, zero_mul]
    refine Finset.sum_eq_zero fun a ha' => ?_
    have hn : x-a ∉ A*J := by
      intro h
      apply hx
      have h' : x-a ∈ J := Ideal.mul_le_right (I := A) (J := J) h
      simpa using J.add_mem h' (ha a ha').1
    simp [H, hn]

lemma ms_tile_rapid (A J f : Ideal (𝓞 K)) (hA : A ≠ 0) (hJ : J ≠ 0) (ha : IsCoprime A f)
    (W : 𝓞 K → ℂ) (Φ : mixedSpace K → ℂ)
    (hb : ∀ x, ‖W x‖ ≤ 1) (hp : ∀ x a, a ∈ f → W (x+a) = W x)
    (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ) (k : ℕ) :
    (fun u => msTile J W Φ u - (Ideal.absNorm A : ℂ) * msTile (A*J) W Φ u)
      =O[𝓝[>] (0 : ℝ)] fun u => u ^ k := by
  obtain ⟨S, hS, hrep, huniq⟩ := ms_reps K A J f hA hJ ha
  let w := fun x => if x ∈ A*J then W x else 0
  have hw (x : 𝓞 K) : ‖w x‖ ≤ 1 := by
    unfold w
    split
    · exact hb x
    · simp
  let N := Ideal.absNorm A
  have hN : 0 < N := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hA)
  let T (a : 𝓞 K) := msTranslate (msEmb K) w a Φ
  have h (a : 𝓞 K) (hmem : a ∈ S) :
      (fun u => T a 1 u - T a 0 u) =O[𝓝[>] (0 : ℝ)] fun u => u ^ k := by
    refine ms_lattice (msEmb K) w a Φ (ms_int_finite K) (ms_int_sum K) hw N hN ?_ hΦ hc k
    intro x
    have ham : N • a ∈ A*J := by
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.absNorm_mem A) (hrep a hmem).1
    have hf : N • a ∈ f := f.nsmul_mem (hrep a hmem).2 N
    unfold w
    rw [ms_multiples A J _ x ham, hp x _ hf]
  refine (Asymptotics.IsBigO.fun_sum h).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h0 (a : 𝓞 K) : T a 0 u = msTile (A*J) W Φ u := by
    simp only [T, msTranslate, zero_smul, add_zero]
    rfl
  rw [Finset.sum_sub_distrib, ms_tile_sum A J f W Φ hc hp S hrep huniq u hu]
  simp only [h0, Finset.sum_const, nsmul_eq_mul, hS]
end IdealLattice

/-! ## Signs and periodic weights -/

open NumberField.InfinitePlace in
lemma ms_real_ne (K : Type) [Field K] [NumberField K] (x : mixedEmbedding.mixedSpace K)
    (hx : mixedEmbedding.norm x ≠ 0) (w : {w : InfinitePlace K // IsReal w}) :
    x.1 w ≠ 0 := by
  have h := mixedEmbedding.norm_ne_zero_iff.mp hx w.1
  rw [mixedEmbedding.normAtPlace_apply_of_isReal w.2] at h
  exact norm_ne_zero_iff.mp h

open NumberField.InfinitePlace in
lemma ms_norm_smooth (K : Type) [Field K] [NumberField K] (x : mixedEmbedding.mixedSpace K)
    (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ ∞ (mixedEmbedding.norm (K := K)) x := by
  change ContDiffAt ℝ ∞ (fun y : mixedEmbedding.mixedSpace K =>
    ∏ w : InfinitePlace K, mixedEmbedding.normAtPlace w y ^ mult w) x
  refine contDiffAt_prod (f := fun (w : InfinitePlace K) (y : mixedEmbedding.mixedSpace K) =>
    mixedEmbedding.normAtPlace w y ^ mult w) ?_
  intro w _
  rcases isReal_or_isComplex w with hw | hw
  · let v : {u : InfinitePlace K // IsReal u} := ⟨w, hw⟩
    have he : ContDiffAt ℝ ∞ (fun y : mixedEmbedding.mixedSpace K => y.1 v) x :=
      (contDiffAt_apply ℝ ℝ v x.1).comp x contDiffAt_fst
    simp only [mixedEmbedding.normAtPlace_apply_of_isReal hw, hw.mult_eq_one, pow_one]
    exact he.norm ℝ (ms_real_ne K x hx v)
  · let v : {u : InfinitePlace K // IsComplex u} := ⟨w, hw⟩
    have he : ContDiffAt ℝ ∞ (fun y : mixedEmbedding.mixedSpace K => y.2 v) x :=
      (contDiffAt_apply ℝ ℂ v x.2).comp x contDiffAt_snd
    simp only [mixedEmbedding.normAtPlace_apply_of_isComplex hw, hw.mult_eq_two]
    exact he.norm_sq ℝ

section Signs
open NumberField.InfinitePlace NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

abbrev msSigns (K : Type) [Field K] := Set {w : InfinitePlace K // IsReal w}

lemma ms_sign_loc (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) :
    ∀ᶠ y in 𝓝 x, signSet y = signSet x := by
  have h : ∀ᶠ y in 𝓝 x, ∀ w : {w : InfinitePlace K // IsReal w},
      y.1 w ≤ 0 ↔ x.1 w ≤ 0 := by
    refine Filter.eventually_all.mpr fun w => ?_
    have hw := ms_real_ne K x hx w
    have hcont : Continuous (fun y : mixedSpace K => y.1 w) :=
      (continuous_apply w).comp continuous_fst
    rcases lt_or_gt_of_ne hw with hn | hp
    · filter_upwards [(hcont.tendsto x).eventually (gt_mem_nhds hn)] with y hy
      exact iff_of_true (le_of_lt hy) hn.le
    · filter_upwards [(hcont.tendsto x).eventually (lt_mem_nhds hp)] with y hy
      exact iff_of_false (not_le_of_gt hy) hp.not_ge
  exact h.mono fun y hy => Set.ext hy

omit [NumberField K] in
lemma ms_sign_smul (x : mixedSpace K) (u : ℝ) (hu : 0 < u) :
    signSet (u • x) = signSet x := by
  ext w
  change u * x.1 w ≤ 0 ↔ x.1 w ≤ 0
  simpa only [mul_zero] using (mul_le_mul_iff_right₀ hu (b := x.1 w) (c := 0))

def msPiece (Φ : mixedSpace K → ℂ) (s : msSigns K) (x : mixedSpace K) : ℂ :=
  if s = signSet x then Φ x else 0

lemma ms_piece_smooth (Φ : mixedSpace K → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0) (s : msSigns K) :
    ContDiff ℝ ∞ (msPiece Φ s) ∧ HasCompactSupport (msPiece Φ s) := by
  constructor
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : mixedEmbedding.norm x = 0
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hz x hx] with y hy
      simp [msPiece, hy]
    · by_cases hs : s = signSet x
      · refine hΦ.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [ms_sign_loc x hx] with y hy
        exact if_pos (hs.trans hy.symm)
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [ms_sign_loc x hx] with y hy
        exact if_neg (fun h => hs (h.trans hy))
  · refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    apply subset_tsupport Φ
    intro h
    exact hx (by simp [msPiece, h])

omit [NumberField K] in
lemma ms_sign_real (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : signSet (mixedEmbedding K (x : K)) = signSet (mixedEmbedding K (y : K)))
    (τ : K →+* ℝ) : 0 < τ (x : K) * τ (y : K) := by
  let φ : K →+* ℂ := Complex.ofRealHom.comp τ
  have hφ : ComplexEmbedding.IsReal φ := by
    apply ComplexEmbedding.isReal_iff.mpr
    apply RingHom.ext
    intro t
    change starRingEnd ℂ ((τ t : ℝ) : ℂ) = ((τ t : ℝ) : ℂ)
    simp
  let v := mkReal ⟨φ, hφ⟩
  have hev (a : K) : (mixedEmbedding K a).1 v = τ a := by
    rw [mixedEmbedding_apply_isReal]
    apply Complex.ofReal_injective
    rw [embedding_of_isReal_apply, show v.1 = InfinitePlace.mk φ from rfl, embedding_mk_eq_of_isReal hφ]
    rfl
  have he : (mixedEmbedding K (x : K)).1 v ≤ 0 ↔ (mixedEmbedding K (y : K)).1 v ≤ 0 :=
    Set.ext_iff.mp hs v
  rw [hev, hev] at he
  have hx' : τ (x : K) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hx
  have hy' : τ (y : K) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hy
  rcases lt_or_gt_of_ne hx' with h | h
  · exact mul_pos_of_neg_of_neg h (lt_of_le_of_ne (he.mp h.le) hy')
  · exact mul_pos h (lt_of_not_ge (mt he.mpr h.not_ge))
end Signs

section Weights
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

/-- On principal ideals the finite modulus and the signs at real places
determine the character. Extend by zero on pairs with no representative. -/
lemma ms_weights (f : Ideal (𝓞 K)) (χ : Ideal (𝓞 K) → ℂ)
    (hb : ∀ I, ‖χ I‖ ≤ 1)
    (hc : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → x - y ∈ f →
      (∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (y : K)) → χ (Ideal.span {x}) = χ (Ideal.span {y})) :
    ∃ W : msSigns K → (𝓞 K) → ℂ, (∀ s x, ‖W s x‖ ≤ 1) ∧
      (∀ s x a, a ∈ f → W s (x+a) = W s x) ∧
      ∀ x : 𝓞 K, x ≠ 0 → W (signSet (mixedEmbedding K (x : K))) x = χ (Ideal.span {x}) := by
  let ρ := Ideal.Quotient.mk f
  have h (s : msSigns K) (r : 𝓞 K ⧸ f) :
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ x : 𝓞 K, x ≠ 0 → ρ x = r →
        signSet (mixedEmbedding K (x : K)) = s → c = χ (Ideal.span {x}) := by
    by_cases hp : ∃ x : 𝓞 K, x ≠ 0 ∧ ρ x = r ∧ signSet (mixedEmbedding K (x : K)) = s
    · obtain ⟨x, hx, hxr, hxs⟩ := hp
      refine ⟨χ (Ideal.span {x}), hb _, fun y hy hyr hys => ?_⟩
      exact hc x y hx hy (Ideal.Quotient.eq.mp (hxr.trans hyr.symm))
        (ms_sign_real x y hx hy (hxs.trans hys.symm))
    · exact ⟨0, by simp, fun x hx hr hs => (hp ⟨x, hx, hr, hs⟩).elim⟩
  choose g hg using h
  refine ⟨fun s x => g s (ρ x), fun s x => (hg s _).1, ?_,
    fun x hx => (hg _ _).2 x hx rfl rfl⟩
  intro s x a ha
  have h0 : ρ a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  change g s (ρ (x+a)) = g s (ρ x)
  rw [map_add, h0, add_zero]

end Weights

section Faces
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

lemma ms_tile_faces (J : Ideal (𝓞 K)) (W : msSigns K → 𝓞 K → ℂ) (χ : Ideal (𝓞 K) → ℂ)
    (he : ∀ x : 𝓞 K, x ≠ 0 → W (signSet (mixedEmbedding K (x : K))) x = χ (Ideal.span {x}))
    (Φ : mixedSpace K → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0) (u : ℝ) (hu : 0 < u) :
    (∑ s : msSigns K, msTile J (W s) (msPiece Φ s) u) =
      msTile J (fun x => χ (Ideal.span {x})) Φ u := by
  let H (s : msSigns K) (x : 𝓞 K) :=
    (if x ∈ J then W s x else 0) * msPiece Φ s (u • mixedEmbedding K (x : K))
  have h (s : msSigns K) (_ : s ∈ Finset.univ) : Summable (H s) :=
    ms_tile_summable _ _ (ms_piece_smooth Φ hΦ hc hz s).2 _ hu
  unfold msTile
  rw [← Summable.tsum_finsetSum h]
  refine tsum_congr fun x => ?_
  by_cases hx : x = 0
  · have h0 : Φ 0 = 0 := (hz 0 (by simp)).self_of_nhds
    simp [H, hx, msPiece, h0]
  · let s := signSet (mixedEmbedding K (x : K))
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
    · simp only [H, msPiece, ms_sign_smul _ _ hu, s, if_true, he x hx]
    · intro b _ hb
      simp [H, msPiece, ms_sign_smul _ _ hu, show b ≠ signSet (mixedEmbedding K (x : K)) from hb]

lemma ms_character_rapid (A J f : Ideal (𝓞 K)) (hA : A ≠ 0) (hJ : J ≠ 0) (ha : IsCoprime A f)
    (χ : Ideal (𝓞 K) → ℂ) (hb : ∀ I, ‖χ I‖ ≤ 1)
    (hres : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → x - y ∈ f →
      (∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (y : K)) → χ (Ideal.span {x}) = χ (Ideal.span {y}))
    (Φ : mixedSpace K → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0) (k : ℕ) :
    (fun u => msTile J (fun x => χ (Ideal.span {x})) Φ u -
      (Ideal.absNorm A : ℂ) * msTile (A*J) (fun x => χ (Ideal.span {x})) Φ u)
      =O[𝓝[>] (0 : ℝ)] fun u => u ^ k := by
  obtain ⟨W, hw, hp, he⟩ := ms_weights f χ hb hres
  have h (s : msSigns K) (_ : s ∈ Finset.univ) :=
    ms_tile_rapid A J f hA hJ ha (W s) (msPiece Φ s) (hw s) (hp s)
      (ms_piece_smooth Φ hΦ hc hz s).1 (ms_piece_smooth Φ hΦ hc hz s).2 k
  refine (Asymptotics.IsBigO.fun_sum h).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ms_tile_faces J W χ he Φ hΦ hc hz u hu,
    ms_tile_faces (A*J) W χ he Φ hΦ hc hz u hu]

end Faces

/-! ## Smooth partition over the units -/

lemma ms_cone (K : Type) [Field K] [NumberField K] :
    ∃ q : mixedEmbedding.mixedSpace K → ℝ,
      ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ (∀ x, 0 ≤ q x) ∧
      ∀ x : mixedEmbedding.mixedSpace K, mixedEmbedding.norm x ≠ 0 →
        mixedEmbedding.norm x < 1 → ∃ u : (𝓞 K)ˣ, 0 < q (u • x) := by
  obtain ⟨R, hR⟩ := (mixedEmbedding.fundamentalCone.isBounded_normLeOne K).subset_ball
    (0 : mixedEmbedding.mixedSpace K)
  have ho : IsOpen (Metric.ball (0 : mixedEmbedding.mixedSpace K) R) := Metric.isOpen_ball
  obtain ⟨q, hqs, hqd, hqr⟩ :
      ∃ q : mixedEmbedding.mixedSpace K → ℝ, Function.support q = Metric.ball 0 R ∧
        ContDiff ℝ ∞ q ∧ Set.range q ⊆ Set.Icc 0 1 :=
    ho.exists_contDiff_support_eq
  have hqc : HasCompactSupport q := by
    rw [hasCompactSupport_def, hqs]
    exact Metric.isBounded_ball.isCompact_closure
  have hqn (x : mixedEmbedding.mixedSpace K) : 0 ≤ q x := (hqr (Set.mem_range_self x)).1
  refine ⟨q, hqd, hqc, hqn, ?_⟩
  intro x hx hx1
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hx
  have hmem : u • x ∈ Function.support q := by
    rw [hqs]
    apply hR
    rw [mixedEmbedding.fundamentalCone.mem_normLeOne, mixedEmbedding.norm_unit_smul]
    exact ⟨hu, hx1.le⟩
  exact ⟨u, lt_of_le_of_ne (hqn _) (Function.mem_support.mp hmem).symm⟩

open NumberField.mixedEmbedding in
lemma ms_unit_local (K : Type) [Field K] [NumberField K] (q : mixedEmbedding.mixedSpace K → ℝ)
    (hc : HasCompactSupport q) (x : mixedEmbedding.mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) :
    ∃ S : Finset (𝓞 K)ˣ, ∀ᶠ y in 𝓝 x, ∀ u : (𝓞 K)ˣ, u ∉ S → q (u • y) = 0 := by
  have ht : IsCompact (tsupport q) := hc
  obtain ⟨C, hC⟩ := ht.isBounded.exists_norm_le
  have hp (w : InfinitePlace K) : 0 < normAtPlace w x :=
    lt_of_le_of_ne (normAtPlace_nonneg w x) (mixedEmbedding.norm_ne_zero_iff.mp hx w).symm
  have hnear : ∀ᶠ y in 𝓝 x, ∀ w : InfinitePlace K, normAtPlace w x / 2 < normAtPlace w y := by
    refine Filter.eventually_all.mpr fun w => ?_
    exact ((continuous_normAtPlace w).tendsto x).eventually
      (eventually_gt_nhds (half_lt_self (hp w)))
  let bound := fun w : InfinitePlace K => C / (normAtPlace w x / 2)
  let R := Finset.univ.sup' Finset.univ_nonempty bound
  have hS := (ms_int_finite K R).preimage (f := fun u : (𝓞 K)ˣ => (u : 𝓞 K))
    _root_.Units.val_injective.injOn
  refine ⟨hS.toFinset, ?_⟩
  filter_upwards [hnear] with y hy
  intro u hu
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  apply hu
  apply hS.mem_toFinset.mpr
  change ‖mixedEmbedding K (u : K)‖ ≤ R
  rw [norm_eq_sup'_normAtPlace]
  refine (Finset.sup'_le_iff _ _).mpr fun w hw => ?_
  refine le_trans ?_ (Finset.le_sup' bound hw)
  refine (le_div_iff₀ (half_pos (hp w))).mpr ?_
  calc
    normAtPlace w (mixedEmbedding K (u : K)) * (normAtPlace w x / 2)
        ≤ normAtPlace w (mixedEmbedding K (u : K)) * normAtPlace w y :=
      mul_le_mul_of_nonneg_left (hy w).le (normAtPlace_nonneg _ _)
    _ = normAtPlace w (u • y) := by rw [unitSMul_smul, map_mul]
    _ ≤ ‖u • y‖ := by
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun v => normAtPlace v (u • y)) hw
    _ ≤ C := hC _ hmem

section Archimedean
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

def msDen (q : mixedSpace K → ℝ) (x : mixedSpace K) := ∑' u : (𝓞 K)ˣ, q (u • x)

lemma ms_den_smooth (q : mixedSpace K → ℝ) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0) :
    ContDiffAt ℝ ∞ (msDen q) x := by
  obtain ⟨S, hS⟩ := ms_unit_local K q hc x hx
  have h : ContDiff ℝ ∞ (fun y => ∑ u ∈ S, q (u • y)) := by
    refine ContDiff.sum fun u _ => hq.comp ?_
    exact (contDiff_const (c := mixedEmbedding K (u : K))).mul contDiff_id
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hS] with y hy
  exact tsum_eq_sum hy

omit [NumberField K] in
lemma ms_den_invariant (q : mixedSpace K → ℝ) (x : mixedSpace K) (v : (𝓞 K)ˣ) :
    msDen q (v • x) = msDen q x := by
  unfold msDen
  simp_rw [← mul_smul]
  exact (Equiv.mulRight v).tsum_eq (fun u => q (u • x))

lemma ms_den_pos (q : mixedSpace K → ℝ) (hc : HasCompactSupport q)
    (hn : ∀ x, 0 ≤ q x) (x : mixedSpace K) (hx : mixedEmbedding.norm x ≠ 0)
    (h : ∃ u : (𝓞 K)ˣ, 0 < q (u • x)) : 0 < msDen q x := by
  obtain ⟨S, hS⟩ := ms_unit_local K q hc x hx
  obtain ⟨u, hu⟩ := h
  exact (summable_of_ne_finset_zero (s := S) hS.self_of_nhds).tsum_pos (fun v => hn _) u hu

/-- Distribute the value of the bump over all choices of generator.
The denominator only needs to be smooth where the bump can be nonzero. -/
lemma ms_partition (K : Type) [Field K] [NumberField K] (B : ℝ → ℂ)
    (hB : ContDiff ℝ ∞ B) (hbs : tsupport B ⊆ Ioo (0 : ℝ) 1) :
    ∃ Φ : mixedSpace K → ℂ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      (∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0) ∧
      ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 →
        ∑' u : (𝓞 K)ˣ, Φ (u • x) = B (mixedEmbedding.norm x) := by
  obtain ⟨q, hq, hc, hn, he⟩ := ms_cone K
  let Φ (x : mixedSpace K) := (q x : ℂ) * (B (mixedEmbedding.norm x) / (msDen q x : ℂ))
  have hz (x : mixedSpace K) (hx : mixedEmbedding.norm x ∉ tsupport B) :
      ∀ᶠ y in 𝓝 x, Φ y = 0 := by
    filter_upwards [((mixedEmbedding.continuous_norm K).tendsto x).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hx)] with y hy
    change B (mixedEmbedding.norm y) = 0 at hy
    simp only [Φ, hy, zero_div, mul_zero]
  have hd (x : mixedSpace K) (hx : mixedEmbedding.norm x ∈ tsupport B) :
      (msDen q x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ms_den_pos q hc hn x (hbs hx).1.ne'
      (he x (hbs hx).1.ne' (hbs hx).2)).ne'
  refine ⟨Φ, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : mixedEmbedding.norm x ∈ tsupport B
    · have h0 := (hbs hx).1.ne'
      have hcast : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      simp only [Φ, div_eq_mul_inv]
      exact (hcast.comp hq).contDiffAt.mul ((hB.contDiffAt.comp x (ms_norm_smooth K x h0)).mul
        ((hcast.contDiffAt.comp x (ms_den_smooth q hq hc x h0)).inv (hd x hx)))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hz x hx)
  · refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    apply subset_tsupport q
    change q x ≠ 0
    intro h
    exact hx (by simp [Φ, h])
  · intro x hx
    exact hz x (fun ht => (hbs ht).1.ne' hx)
  · intro x hx
    simp only [Φ, ms_den_invariant, norm_unit_smul, tsum_mul_right, ← Complex.ofReal_tsum]
    by_cases hs : mixedEmbedding.norm x ∈ tsupport B
    · exact mul_div_cancel₀ _ (hd x hs)
    · rw [image_eq_zero_of_notMem_tsupport hs, zero_div, mul_zero]

end Archimedean

/-! ## Ray characters and ideal classes -/

lemma ms_residue (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)) (hf : f ≠ ⊥)
    (χ : Ideal (𝓞 K) → ℂ)
    (hm : ∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J)
    (hz : ∀ I : Ideal (𝓞 K), ¬ IsCoprime I f → χ I = 0)
    (hr : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
      χ (Ideal.span {α}) = 1)
    (x y : 𝓞 K) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x-y ∈ f)
    (hs : ∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (y : K)) :
    χ (Ideal.span {x}) = χ (Ideal.span {y}) := by
  let ρ := Ideal.Quotient.mk f
  have he : ρ x = ρ y := Ideal.Quotient.eq.mpr hxy
  by_cases hu : IsUnit (ρ x)
  · let : Finite (𝓞 K ⧸ f) := f.finiteQuotientOfFreeOfNeBot hf
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos hu.unit).ne'
    have hp : ρ x ^ (n+1) = 1 := by
      have h := Units.ext_iff.mp (pow_orderOf_eq_one hu.unit)
      rw [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one, hn] at h
      exact h
    -- Multiplication by z makes both generators totally positive and congruent to one.
    let z := (x ^ n)^2 * x
    have hz0 : z ≠ 0 := mul_ne_zero (pow_ne_zero 2 (pow_ne_zero n hx)) hx
    have hzx : ρ (z*x) = 1 := by
      have h : z*x = (x^(n+1))^2 := by
        unfold z
        rw [pow_succ]
        ring
      rw [h, map_pow, map_pow, hp, one_pow]
    have hzy : ρ (z*y) = 1 := by rw [map_mul, ← he, ← map_mul, hzx]
    have hxτ (τ : K →+* ℝ) : τ (x : K) ≠ 0 := left_ne_zero_of_mul (hs τ).ne'
    have hmul (t : 𝓞 K) (ht : t ≠ 0) (ht1 : ρ (z*t) = 1)
        (hst : ∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (t : K)) :
        χ (Ideal.span {z}) * χ (Ideal.span {t}) = 1 := by
      rw [← hm, Ideal.span_singleton_mul_span_singleton]
      apply hr _ (mul_ne_zero hz0 ht)
      · exact Ideal.Quotient.eq.mp (ht1.trans (map_one ρ).symm)
      · intro τ
        change 0 < τ (algebraMap (𝓞 K) K (z*t))
        simp only [z, map_mul, map_pow, mul_assoc]
        exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero n (hxτ τ))) (hst τ)
    have h1 := hmul x hx hzx (fun τ => by rw [← sq]; exact sq_pos_of_ne_zero (hxτ τ))
    have h2 := hmul y hy hzy hs
    have hne : χ (Ideal.span {z}) ≠ 0 := by
      intro h
      rw [h, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ hne (h1.trans h2.symm)
  · have hzero (t : 𝓞 K) (ht : ρ x = ρ t) : χ (Ideal.span {t}) = 0 := by
      apply hz
      intro hc
      obtain ⟨a, ha, b, hb, hab⟩ := hc.exists
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
      apply hu
      rw [ht]
      refine isUnit_iff_exists_inv.mpr ⟨ρ u, ?_⟩
      have hb0 : ρ b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
      have h := congrArg ρ hab
      rwa [map_add, map_mul, hb0, add_zero, map_one] at h
    exact (hzero x rfl).trans (hzero y he).symm

lemma ms_classes (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K)) :
    ∃ S : Finset (Ideal (𝓞 K))⁰, (∀ J ∈ S, IsCoprime J.1 f) ∧
      ∀ I : (Ideal (𝓞 K))⁰, IsCoprime I.1 f →
        ∃! J, J ∈ S ∧ Submodule.IsPrincipal ((I*J : (Ideal (𝓞 K))⁰).1) := by
  let C := {c : ClassGroup (𝓞 K) // ∃ J : (Ideal (𝓞 K))⁰,
    IsCoprime J.1 f ∧ ClassGroup.mk0 J = c}
  let : Fintype C := Fintype.ofFinite C
  let rep (c : C) : (Ideal (𝓞 K))⁰ := Classical.choose c.2
  have hrep (c : C) : IsCoprime (rep c).1 f ∧ ClassGroup.mk0 (rep c) = c.1 :=
    Classical.choose_spec c.2
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · intro J hJ
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hJ
    exact (hrep c).1
  intro I hi
  -- The inverse class is represented by a power of I, still coprime to f.
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos (ClassGroup.mk0 I)).ne'
  change orderOf (ClassGroup.mk0 I) = n + 1 at hn
  have hpow : ClassGroup.mk0 I * ClassGroup.mk0 (I ^ n) = 1 := by
    rw [map_pow, ← pow_succ', ← hn, pow_orderOf_eq_one]
  have hcop : IsCoprime (I ^ n : (Ideal (𝓞 K))⁰).1 f := by
    change IsCoprime (I.1 ^ n) f
    exact hi.pow_left
  let c : C := ⟨ClassGroup.mk0 (I ^ n), I ^ n, hcop, rfl⟩
  have hprincipal (d : C) : Submodule.IsPrincipal ((I * rep d : (Ideal (𝓞 K))⁰).1) ↔
      ClassGroup.mk0 I * d.1 = 1 := by
    rw [← (hrep d).2, ← map_mul]
    exact (ClassGroup.mk0_eq_one_iff (I * rep d).2).symm
  have hc : ClassGroup.mk0 I * c.1 = 1 := hpow
  refine ⟨rep c, ⟨Finset.mem_image_of_mem rep (Finset.mem_univ c),
    (hprincipal c).mpr hc⟩, ?_⟩
  rintro J ⟨hJ, hp⟩
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hJ
  have hed : d.1 = c.1 := mul_left_cancel (((hprincipal d).mp hp).trans hc.symm)
  exact congrArg rep (Subtype.ext hed)

/-! ## From generators to ideals -/

lemma ms_scaled_norm (K : Type) [Field K] [NumberField K]
    (I J : (Ideal (𝓞 K))⁰) (x : 𝓞 K) (hx : Ideal.span {x} = I.1 * J.1)
    (t : ℝ) (ht : 0 < t) :
    mixedEmbedding.norm (((t / (Ideal.absNorm J.1 : ℝ)) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) •
      mixedEmbedding K (x : K)) = (Ideal.absNorm I.1 : ℝ) * t := by
  have hJ : 0 < (Ideal.absNorm J.1 : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hq := (div_pos ht hJ).le
  have hd : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  have hn : mixedEmbedding.norm (mixedEmbedding K (x : K)) =
      (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast,
      Int.cast_abs, Algebra.coe_norm_int, mixedEmbedding.norm_eq_norm]
  rw [mixedEmbedding.norm_smul, abs_of_nonneg (Real.rpow_nonneg hq _),
    Real.rpow_inv_natCast_pow hq hd, hn, hx, map_mul, Nat.cast_mul, mul_left_comm,
    div_mul_cancel₀ _ hJ.ne']

lemma ms_orbit (K : Type) [Field K] [NumberField K] (x : 𝓞 K) (hx : x ≠ 0)
    (g : 𝓞 K → ℂ) :
    (∑' y : {y : 𝓞 K // Ideal.span {y} = Ideal.span {x}}, g y.val) =
      ∑' u : (𝓞 K)ˣ, g (u.val * x) := by
  let e : (𝓞 K)ˣ → {y : 𝓞 K // Ideal.span {y} = Ideal.span {x}} := fun u =>
    ⟨u.val * x, Ideal.span_singleton_eq_span_singleton.mpr
      (associated_unit_mul_left x u.val u.isUnit)⟩
  have he : Function.Bijective e := by
    constructor
    · intro u v huv
      have h : u.val * x = v.val * x := congrArg Subtype.val huv
      exact Units.ext (mul_right_cancel₀ hx h)
    · intro y
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp y.property.symm
      refine ⟨u, Subtype.ext ?_⟩
      change u.val * x = y.val
      rw [mul_comm]
      exact hu
  exact ((Equiv.ofBijective e he).tsum_eq (fun y => g y.val)).symm

lemma ms_orbit_smul (K : Type) [Field K] [NumberField K] (u : (𝓞 K)ˣ) (x : 𝓞 K)
    (v : ℝ) :
    v • mixedEmbedding K ((u.val * x : 𝓞 K) : K) =
      u • (v • mixedEmbedding K (x : K)) := by
  change v • mixedEmbedding K ((u : K) * (x : K)) =
    mixedEmbedding K (u : K) * (v • mixedEmbedding K (x : K))
  rw [map_mul, mul_smul_comm]

section PrincipalFibres
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

lemma ms_fibres (J : (Ideal (𝓞 K))⁰) (g : 𝓞 K → ℂ) (hg : Summable g)
    (h0 : g 0 = 0) (hs : ∀ x, g x ≠ 0 → x ∈ J.1) :
    (∑' x, g x) =
      ∑' I : (Ideal (𝓞 K))⁰, ∑' y : {y : 𝓞 K // Ideal.span {y} = I.1 * J.1}, g y.val := by
  let π (x : 𝓞 K) := Ideal.span {x}
  let G (M : Ideal (𝓞 K)) := ∑' y : {y // π y = M}, g y.val
  let e (I : (Ideal (𝓞 K))⁰) := I.1 * J.1
  have hJ := nonZeroDivisors.ne_zero J.2
  have he : Function.Injective e := fun _ _ h => Subtype.ext (mul_right_cancel₀ hJ h)
  have hsup : Function.support G ⊆ Set.range e := by
    intro M hM
    obtain ⟨x, hx⟩ : ∃ x : {y // π y = M}, g x.val ≠ 0 := by
      by_contra! h
      exact hM (by simp [G, h])
    have hnx : x.val ≠ 0 := fun h => hx (h ▸ h0)
    have hm : M ≠ 0 := by
      rw [← x.property, Ideal.zero_eq_bot]
      exact Ideal.span_singleton_eq_bot.not.mpr hnx
    have hd : J.1 ∣ M := by
      rw [← x.property, Ideal.dvd_iff_le]
      exact (Ideal.span_singleton_le_iff_mem _).mpr (hs x.val hx)
    obtain ⟨I, hI⟩ := hd
    have hi : I ≠ 0 := fun h => hm (by rw [hI, h, mul_zero])
    exact ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩, (mul_comm I J.1).trans hI.symm⟩
  exact ((hg.hasSum.tsum_fiberwise π).tsum_eq).symm.trans (he.tsum_eq hsup).symm

def msScale (J : (Ideal (𝓞 K))⁰) (t : ℝ) :=
  (t / (Ideal.absNorm J.1 : ℝ)) ^ ((Module.finrank ℚ K : ℝ)⁻¹)

lemma ms_scale_pos (J : (Ideal (𝓞 K))⁰) (t : ℝ) (ht : 0 < t) : 0 < msScale J t :=
  Real.rpow_pos_of_pos (div_pos ht (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J))) _

def msClassSum (J : (Ideal (𝓞 K))⁰) (χ : Ideal (𝓞 K) → ℂ) (B : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑' I : (Ideal (𝓞 K))⁰, if Submodule.IsPrincipal (I.1 * J.1) then
    χ I.1 * B ((Ideal.absNorm I.1 : ℝ)*t) else 0

lemma ms_tile_eq (J : (Ideal (𝓞 K))⁰) (χ : Ideal (𝓞 K) → ℂ)
    (hm : ∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J)
    (B : ℝ → ℂ) (Φ : mixedSpace K → ℂ) (hc : HasCompactSupport Φ)
    (hz : Φ 0 = 0) (he : ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 →
      ∑' u : (𝓞 K)ˣ, Φ (u • x) = B (mixedEmbedding.norm x))
    (t : ℝ) (ht : 0 < t) :
    msTile J.1 (fun x => χ (Ideal.span {x})) Φ (msScale J t) = χ J.1 * msClassSum J χ B t := by
  let g (x : 𝓞 K) := (if x ∈ J.1 then χ (Ideal.span {x}) else 0) *
    Φ (msScale J t • mixedEmbedding K (x : K))
  have hg : Summable g := ms_tile_summable _ _ hc _ (ms_scale_pos J t ht)
  have hs (x : 𝓞 K) (h : g x ≠ 0) : x ∈ J.1 := by
    by_contra h'
    exact h (by simp [g, h'])
  change (∑' x, g x) = _
  rw [ms_fibres J g hg (by simp [g, hz]) hs, msClassSum, ← tsum_mul_left]
  refine tsum_congr fun I => ?_
  by_cases hp : Submodule.IsPrincipal (I.1 * J.1)
  · rw [if_pos hp]
    obtain ⟨x, hx⟩ := (Submodule.isPrincipal_iff _).mp hp
    change I.1 * J.1 = Ideal.span {x} at hx
    have hne : x ≠ 0 := by
      intro h
      have hm0 := nonZeroDivisors.ne_zero (I*J).2
      exact hm0 (hx.trans ((Ideal.span_singleton_eq_bot.mpr h).trans Ideal.zero_eq_bot.symm))
    rw [hx, ms_orbit K x hne g]
    have hn : mixedEmbedding.norm (msScale J t • mixedEmbedding K (x : K)) =
        (Ideal.absNorm I.1 : ℝ)*t := ms_scaled_norm K I J x hx.symm t ht
    have hpos : 0 < (Ideal.absNorm I.1 : ℝ)*t :=
      mul_pos (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)) ht
    have hB := he _ ((hpos.trans_eq hn.symm).ne')
    rw [hn] at hB
    rw [← hB, ← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr
    intro u
    have heq : Ideal.span {u.val*x} = I.1*J.1 := by
      rw [hx, Ideal.span_singleton_eq_span_singleton]
      exact associated_unit_mul_left x u.val u.isUnit
    have hmem : u.val*x ∈ J.1 := by
      rw [← Ideal.span_singleton_le_iff_mem, heq]
      exact Ideal.mul_le_right
    unfold g
    rw [if_pos hmem, heq, hm, ms_orbit_smul]
    ring
  · rw [if_neg hp, mul_zero]
    have : IsEmpty {y : 𝓞 K // Ideal.span {y} = I.1 * J.1} :=
      ⟨fun y => hp ((Submodule.isPrincipal_iff _).mpr ⟨y.1,y.2.symm⟩)⟩
    exact tsum_empty

end PrincipalFibres

/-! ## Assembly of the smoothed series -/

section Assembly
open NumberField.mixedEmbedding
variable {K : Type} [Field K] [NumberField K]

lemma ms_sum_classes (f : Ideal (𝓞 K)) (χ : Ideal (𝓞 K) → ℂ)
    (hz : ∀ I, ¬ IsCoprime I f → χ I = 0) (B : ℝ → ℂ)
    (hbs : tsupport B ⊆ Ioo (0 : ℝ) 1) (S : Finset (Ideal (𝓞 K))⁰)
    (hs : ∀ I : (Ideal (𝓞 K))⁰, IsCoprime I.1 f →
      ∃! J, J ∈ S ∧ Submodule.IsPrincipal ((I*J : (Ideal (𝓞 K))⁰).1))
    (A : (Ideal (𝓞 K))⁰) (ha : IsCoprime A.1 f) (t : ℝ) (ht : 0 < t) :
    (∑ J ∈ S, msClassSum (A*J) χ B t) =
      ∑' I : (Ideal (𝓞 K))⁰, χ I.1 * B ((Ideal.absNorm I.1 : ℝ)*t) := by
  let H (J I : (Ideal (𝓞 K))⁰) :=
    if Submodule.IsPrincipal (I.1 * (A*J : (Ideal (𝓞 K))⁰).1)
      then χ I.1 * B ((Ideal.absNorm I.1 : ℝ)*t) else 0
  have hsum (J : (Ideal (𝓞 K))⁰) (_ : J ∈ S) : Summable (H J) := by
    refine summable_of_ne_finset_zero (s := (ms_absfinite K (1/t)).toFinset) ?_
    intro I hi
    have he : B ((Ideal.absNorm I.1 : ℝ)*t) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => hi ?_
      exact (ms_absfinite K (1/t)).mem_toFinset.mpr ((le_div_iff₀ ht).mpr (hbs h).2.le)
    simp [H, he]
  change (∑ J ∈ S, ∑' I, H J I) = _
  rw [← Summable.tsum_finsetSum hsum]
  refine tsum_congr fun I => ?_
  by_cases hi : IsCoprime I.1 f
  · obtain ⟨J, ⟨hj, hpr⟩, huniq⟩ := hs (I*A) (hi.mul_left ha)
    rw [Finset.sum_eq_single_of_mem J hj]
    · unfold H
      exact if_pos (by rw [mul_assoc] at hpr; exact hpr)
    · intro L hl hne
      unfold H
      refine if_neg fun h => hne (huniq L ⟨hl, ?_⟩)
      rw [mul_assoc]
      exact h
  · simp [H, hz I.1 hi]

lemma ms_scale_mul (A J : (Ideal (𝓞 K))⁰) (t : ℝ) :
    msScale (A*J) ((Ideal.absNorm A.1 : ℝ)*t) = msScale J t := by
  have hn : (Ideal.absNorm A.1 : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)).ne'
  simp only [msScale, Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_div_mul_left _ _ hn]

lemma ms_class_rapid (A J : (Ideal (𝓞 K))⁰) (f : Ideal (𝓞 K)) (ha : IsCoprime A.1 f)
    (χ : Ideal (𝓞 K) → ℂ) (hb : ∀ I, ‖χ I‖ ≤ 1) (hJ : χ J.1 ≠ 0)
    (hm : ∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J)
    (hres : ∀ x y : 𝓞 K, x ≠ 0 → y ≠ 0 → x - y ∈ f →
      (∀ τ : K →+* ℝ, 0 < τ (x : K) * τ (y : K)) → χ (Ideal.span {x}) = χ (Ideal.span {y}))
    (B : ℝ → ℂ) (Φ : mixedSpace K → ℂ) (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hz : ∀ x, mixedEmbedding.norm x = 0 → ∀ᶠ y in 𝓝 x, Φ y = 0)
    (he : ∀ x : mixedSpace K, mixedEmbedding.norm x ≠ 0 →
      ∑' u : (𝓞 K)ˣ, Φ (u • x) = B (mixedEmbedding.norm x)) (k : ℕ) :
    (fun t => msClassSum J χ B t -
      (((Ideal.absNorm A.1 : ℝ) : ℂ) * χ A.1) * msClassSum (A*J) χ B ((Ideal.absNorm A.1 : ℝ)*t))
      =O[𝓝[>] (0 : ℝ)] fun t => t ^ k := by
  have h := ms_character_rapid A.1 J.1 f (nonZeroDivisors.ne_zero A.2)
    (nonZeroDivisors.ne_zero J.2) ha χ hb hres Φ hΦ hc hz
  have ht := ms_scale (Module.finrank ℚ K) Module.finrank_pos (Ideal.absNorm J.1 : ℝ)
    (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)) _ h k
  apply (isBigO_const_mul_left_iff hJ).mp
  refine ht.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have h0 : Φ 0 = 0 := (hz 0 (by simp)).self_of_nhds
  have hA : 0 < (Ideal.absNorm A.1 : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  have h1 := ms_tile_eq J χ hm B Φ hc h0 he t ht'
  have h2 := ms_tile_eq (A*J) χ hm B Φ hc h0 he _ (mul_pos hA (show 0 < t from ht'))
  rw [ms_scale_mul, Submonoid.coe_mul, hm] at h2
  change msTile J.1 (fun x => χ (Ideal.span {x})) Φ (msScale J t) -
    (Ideal.absNorm A.1 : ℂ) * msTile (A.1*J.1) (fun x => χ (Ideal.span {x})) Φ (msScale J t) = _
  rw [h1, h2, Complex.ofReal_natCast]
  ring

end Assembly

/-- Killing the sublattice of multiples of an auxiliary ideal removes
the main term for each ideal class separately. -/
lemma ms_decay {K : Type} [Field K] [NumberField K] (f : Ideal (𝓞 K)) (hf : f ≠ ⊥)
    (χ : Ideal (𝓞 K) → ℂ) (hm : ∀ I J : Ideal (𝓞 K), χ (I*J) = χ I * χ J)
    (hz : ∀ I, ¬ IsCoprime I f → χ I = 0)
    (hn : ∀ I, IsCoprime I f → χ I ≠ 0) (hb : ∀ I, ‖χ I‖ ≤ 1)
    (hr : ∀ α : 𝓞 K, α ≠ 0 → α - 1 ∈ f → (∀ τ : K →+* ℝ, 0 < τ (α : K)) →
      χ (Ideal.span {α}) = 1) :
    msRapid (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ)) (fun I => χ I.1) := by
  intro A ha B hB _ hbs k
  have hA : IsCoprime A.1 f := of_not_not fun h => ha (hz A.1 h)
  obtain ⟨S, hc, hs⟩ := ms_classes K f
  obtain ⟨Φ, hΦ, hcomp, hzero, he⟩ := ms_partition K B hB hbs
  have h (J : (Ideal (𝓞 K))⁰) (hj : J ∈ S) :=
    ms_class_rapid A J f hA χ hb (hn J.1 (hc J hj)) hm (ms_residue K f hf χ hm hz hr)
      B Φ hΦ hcomp hzero he k
  refine (Asymptotics.IsBigO.fun_sum h).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 < t := ht
  have hnorm : 0 < (Ideal.absNorm A.1 : ℝ) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  have h1 := ms_sum_classes f χ hz B hbs S hs 1 (by change IsCoprime (1 : Ideal (𝓞 K)) f; exact isCoprime_one_left) t hpos
  simp only [one_mul] at h1
  have h2 := ms_sum_classes f χ hz B hbs S hs A hA _ (mul_pos hnorm hpos)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  rfl

theorem ms_continuation : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ f hf χ _ hm hz horder hr hsum
  obtain ⟨n, hn, he⟩ := horder
  have h1 (I : Ideal (𝓞 K)) (hi : IsCoprime I f) : ‖χ I‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (he I hi) hn.ne'
  have hne (I : Ideal (𝓞 K)) (hi : IsCoprime I f) : χ I ≠ 0 :=
    norm_ne_zero_iff.mp ((h1 I hi).trans_ne one_ne_zero)
  have hb (I : Ideal (𝓞 K)) : ‖χ I‖ ≤ 1 := by
    by_cases hi : IsCoprime I f
    · exact (h1 I hi).le
    · simp [hz I hi]
  let q := fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ)
  let c := fun I : (Ideal (𝓞 K))⁰ => χ I.1
  have hq (I : (Ideal (𝓞 K))⁰) : 1 ≤ q I := by
    unfold q
    exact_mod_cast Nat.succ_le_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hc (z : ℂ) : ∃ j, 1 < q j ∧ c j = 1 ∧
      (z ≠ 1 → Complex.exp ((Real.log (q j) : ℂ) * (1-z)) ≠ 1) := by
    obtain ⟨j, hj, _, hχ, h⟩ := ms_choose K f hf χ hz hr z
    exact ⟨j, hj, hχ, h⟩
  obtain ⟨F, hF, hf0, hFs⟩ := ms_regular q c hq (ms_absfinite K) (fun I => hb I.1) hsum
    (ms_decay f hf χ hm hz hne hb hr) hc
  refine ⟨F, hF, ?_, hFs⟩
  rintro ⟨I, hi, hcop, hχ⟩
  exact hf0 ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hi⟩, hne I hcop, hχ⟩

end

end RayContinuation

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := RayContinuation.ms_continuation
