import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1`:
Duality from `L^p → L^1` Fourier restriction on `B(0, 1 / 2)` to `L^∞ → L^q` Fourier extension
on `ℝ^{d + 1}` for Holder conjugate `p, q` and any continuous graph phase `φ`.

Proof method:
1. Show the extension integral `Eg(x) = ∫_{u ∈ B(0, 1/2)} e(-⟨x, (u, φ(u))⟩) g(u) du` is
   continuous and globally bounded by `M = vol(B(0, 1/2))`.
2. For each radius `R = n + 1`, form the dualizing test function
   `F(x) = 1_{B(0, R)}(x) * ‖Eg(x)‖^{q - 1} * conj(Eg(x)) / ‖Eg(x)‖`, which satisfies
   `∫ F(x) Eg(x) dx = ∫_{B(0, R)} ‖Eg(x)‖^q dx =: I` and `‖F‖_{L^p} = I^{1 / p}`.
3. Approximate `F` in `L^p` by Schwartz functions `f₀` (`SchwartzMap.denseRange_toLpCLM`) and
   multiply by a smooth `ContDiffBump` supported on `B(0, R + 1)` and equal to `1` on `B(0, R)`.
   The resulting compactly supported Schwartz function `f` approximates `F` in both `L^p` and `L^1`.
4. Apply Fubini and the restriction hypothesis to `f`, send the approximation error to `0` to get
   `I ≤ C * I^{1 / p}`, hence `I ≤ C^q`, and conclude on `ℝ^{d + 1}` by monotone convergence.
-/

namespace OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform Topology

def graphPt {d : ℕ} (φ : Space d → ℝ) (u : Space d) : Space (d + 1) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp u) (φ u))

private lemma continuousOn_graphPt {d : ℕ} {φ : Space d → ℝ} {s : Set (Space d)}
    (hφ : ContinuousOn φ s) : ContinuousOn (graphPt φ) s := by
  unfold graphPt
  have hpi : ContinuousOn (fun u : Space d =>
      (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) (φ u) : Fin (d + 1) → ℝ)) s := by
    refine continuousOn_pi.mpr fun i => Fin.lastCases ?_ ?_ i
    · simpa only [Fin.snoc_last] using hφ
    · intro j
      simpa only [Fin.snoc_castSucc] using
        (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).continuousOn
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).continuousOn.comp hpi
    (fun _ _ => Set.mem_univ _)

private lemma measurable_indicator_of_continuousOn_isOpen {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [BorelSpace β] [Zero β] {s : Set α} (hs : IsOpen s)
    {f : α → β} (hf : ContinuousOn f s) : Measurable (Set.indicator s f) := by
  refine measurable_of_isOpen fun W hW => ?_
  have hpre : Set.indicator s f ⁻¹' W = (s ∩ f ⁻¹' W) ∪ (sᶜ ∩ {x : α | (0 : β) ∈ W}) := by
    ext x
    by_cases hx : x ∈ s
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  rw [hpre]
  have h1 : MeasurableSet (s ∩ f ⁻¹' W) := (hf.isOpen_inter_preimage hs hW).measurableSet
  have h2 : MeasurableSet (sᶜ ∩ {x : α | (0 : β) ∈ W}) := by
    by_cases h0 : (0 : β) ∈ W
    · simp [h0, hs.measurableSet.compl]
    · simp [h0]
  exact h1.union h2

lemma continuous_extOp {d : ℕ} {φ : Space d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) (1 / 2)))
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1) :
    Continuous (fun x : Space (d + 1) =>
      ∫ u in Metric.ball (0 : Space d) (1 / 2),
        (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) := by
  let μB : Measure (Space d) := volume.restrict (Metric.ball (0 : Space d) (1 / 2))
  have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  have hgr : Measurable (Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ)) :=
    measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball (continuousOn_graphPt hφ)
  refine continuous_of_dominated (bound := fun _ : Space d => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · intro x
    have hchar : Measurable (fun u : Space d =>
        (Real.fourierChar (-⟪x, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) u⟫) : ℂ)) :=
      (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
        ((continuous_inner.measurable.comp (measurable_const.prodMk hgr)).neg)
    refine (hchar.mul hg_meas).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
    change (Real.fourierChar (-⟪x, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) u⟫) : ℂ) * g u = _
    rw [Set.indicator_of_mem hu]
  · intro x
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact hg_le u hu
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u _
    have hin : Continuous (fun x : Space (d + 1) => -⟪x, graphPt φ u⟫) :=
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
    exact ((continuous_subtype_val.comp Real.continuous_fourierChar).comp hin).mul continuous_const

private lemma norm_extOp_le {d : ℕ} {φ : Space d → ℝ}
    {g : Space d → ℂ} (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    (x : Space (d + 1)) :
    ‖∫ u in Metric.ball (0 : Space d) (1 / 2),
        (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u‖ ≤
      (volume (Metric.ball (0 : Space d) (1 / 2))).toReal := by
  let μB : Measure (Space d) := volume.restrict (Metric.ball (0 : Space d) (1 / 2))
  have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  calc ‖∫ u in Metric.ball (0 : Space d) (1 / 2),
          (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u‖
      ≤ ∫ u in Metric.ball (0 : Space d) (1 / 2),
          ‖(Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u in Metric.ball (0 : Space d) (1 / 2), (1 : ℝ) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const 1) ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
        rw [norm_mul, Circle.norm_coe, one_mul]
        exact hg_le u hu
    _ = (volume (Metric.ball (0 : Space d) (1 / 2))).toReal := by simp [Measure.real]

private lemma fubini_pairing {d : ℕ} {φ : Space d → ℝ}
    (hφ : ContinuousOn φ (Metric.ball (0 : Space d) (1 / 2)))
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    (f : SchwartzMap (Space (d + 1)) ℂ) :
    ∫ x : Space (d + 1), f x *
        (∫ u in Metric.ball (0 : Space d) (1 / 2),
          (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) =
      ∫ u in Metric.ball (0 : Space d) (1 / 2),
        g u * 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u) := by
  let μB : Measure (Space d) := volume.restrict (Metric.ball (0 : Space d) (1 / 2))
  have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
  have hprod_int : Integrable
      (fun p : Space (d + 1) × Space d =>
        f p.1 * ((Real.fourierChar (-⟪p.1, graphPt φ p.2⟫) : ℂ) * g p.2))
      ((volume : Measure (Space (d + 1))).prod μB) := by
    have hdom : Integrable (fun p : Space (d + 1) × Space d => ‖f p.1‖)
        ((volume : Measure (Space (d + 1))).prod μB) := by
      have h1 : Integrable (fun x : Space (d + 1) => ‖f x‖) volume := f.integrable.norm
      have h2 : Integrable (fun _ : Space d => (1 : ℝ)) μB := integrable_const 1
      simpa using h1.mul_prod h2
    have hmeas_prod : AEStronglyMeasurable
        (fun p : Space (d + 1) × Space d =>
          f p.1 * ((Real.fourierChar (-⟪p.1, graphPt φ p.2⟫) : ℂ) * g p.2))
        ((volume : Measure (Space (d + 1))).prod μB) := by
      have hgr : Measurable (Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ)) :=
        measurable_indicator_of_continuousOn_isOpen Metric.isOpen_ball (continuousOn_graphPt hφ)
      have hchar : Measurable (fun p : Space (d + 1) × Space d =>
          (Real.fourierChar (-⟪p.1, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) p.2⟫) : ℂ)) :=
        (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
          ((continuous_inner.measurable.comp (measurable_fst.prodMk (hgr.comp measurable_snd))).neg)
      have hm : Measurable (fun p : Space (d + 1) × Space d =>
          f p.1 * ((Real.fourierChar (-⟪p.1, Set.indicator (Metric.ball (0 : Space d) (1 / 2)) (graphPt φ) p.2⟫) : ℂ) * g p.2)) :=
        (f.continuous.measurable.comp measurable_fst).mul (hchar.mul (hg_meas.comp measurable_snd))
      refine hm.aestronglyMeasurable.congr ?_
      have hae : ∀ᵐ p ∂((volume : Measure (Space (d + 1))).prod μB),
          p.2 ∈ Metric.ball (0 : Space d) (1 / 2) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
      filter_upwards [hae] with p hp
      rw [Set.indicator_of_mem hp]
    refine hdom.mono' hmeas_prod ?_
    have hae : ∀ᵐ p ∂((volume : Measure (Space (d + 1))).prod μB),
        p.2 ∈ Metric.ball (0 : Space d) (1 / 2) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
    filter_upwards [hae] with p hp
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
    calc ‖f p.1‖ * ‖g p.2‖ ≤ ‖f p.1‖ * 1 := by gcongr; exact hg_le p.2 hp
      _ = ‖f p.1‖ := mul_one _
  calc ∫ x : Space (d + 1), f x *
          (∫ u in Metric.ball (0 : Space d) (1 / 2),
            (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u)
      = ∫ x : Space (d + 1), ∫ u in Metric.ball (0 : Space d) (1 / 2),
          f x * ((Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact (integral_const_mul _ _).symm
    _ = ∫ u in Metric.ball (0 : Space d) (1 / 2), ∫ x : Space (d + 1),
          f x * ((Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u) :=
        integral_integral_swap hprod_int
    _ = ∫ u in Metric.ball (0 : Space d) (1 / 2),
          g u * 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u) := by
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ => ?_
        have hrew : (fun x : Space (d + 1) => f x * ((Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u)) =
            fun x => g u * ((Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * f x) := by
          ext x; ring
        rw [hrew, integral_const_mul, Real.fourier_eq]
        simp_rw [Circle.smul_def, smul_eq_mul]

lemma ball_bound_of_rest {d : ℕ} {p q : ℝ≥0∞}
    (hp1 : 1 < p) (hp_top : p < ⊤) (hpq : p.toReal.HolderConjugate q.toReal) (hq_top : q < ⊤)
    {φ : Space d → ℝ} (hφ : ContinuousOn φ (Metric.ball (0 : Space d) (1 / 2)))
    {C : ℝ} (hC_pos : 0 < C)
    (hrest : ∀ f : SchwartzMap (Space (d + 1)) ℂ,
      ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
        ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ ≤
      ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume)
    {g : Space d → ℂ} (hg_meas : Measurable g)
    (hg_le : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2), ‖g u‖ ≤ 1)
    {R : ℝ} (hR_pos : 0 < R) :
    ∫⁻ x in Metric.ball (0 : Space (d + 1)) R,
      ‖∫ u in Metric.ball (0 : Space d) (1 / 2),
        (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u‖ₑ ^ q.toReal ≤
    ENNReal.ofReal (C ^ q.toReal) := by
  classical
  let Eg : Space (d + 1) → ℂ := fun x =>
    ∫ u in Metric.ball (0 : Space d) (1 / 2),
      (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u
  have hEg_cont : Continuous Eg := continuous_extOp hφ hg_meas hg_le
  set M : ℝ := (volume (Metric.ball (0 : Space d) (1 / 2))).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hEg_le : ∀ x : Space (d + 1), ‖Eg x‖ ≤ M := norm_extOp_le hg_le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_r_pos : 0 < p.toReal := hpq.pos
  have hq_r_gt1 : 1 < q.toReal := hpq.symm.lt
  have hq_r_pos : 0 < q.toReal := hpq.symm.pos
  have hq_sub1_pos : 0 < q.toReal - 1 := by linarith
  have hI_int : IntegrableOn (fun x : Space (d + 1) => ‖Eg x‖ ^ q.toReal)
      (Metric.ball (0 : Space (d + 1)) R) volume := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) :=
      ⟨by simp [measure_ball_lt_top]⟩
    refine Integrable.of_bound ((hEg_cont.norm.rpow_const fun _ => Or.inr hq_r_pos.le).aestronglyMeasurable)
      (M ^ q.toReal) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hEg_le x) hq_r_pos.le
  set I : ℝ := ∫ x in Metric.ball (0 : Space (d + 1)) R, ‖Eg x‖ ^ q.toReal
  have hI_nn : 0 ≤ I := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hlhs_eq : ∫⁻ x in Metric.ball (0 : Space (d + 1)) R, ‖Eg x‖ₑ ^ q.toReal = ENNReal.ofReal I := by
    rw [ofReal_integral_eq_lintegral_ofReal hI_int
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_r_pos.le]
  rw [hlhs_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hI_nn.eq_or_lt with hI0 | hI_pos
  · rw [← hI0]; exact Real.rpow_nonneg hC_pos.le _
  let F : Space (d + 1) → ℂ := fun x =>
    if x ∈ Metric.ball (0 : Space (d + 1)) R then
      if Eg x = 0 then 0
      else ((‖Eg x‖ ^ (q.toReal - 1) : ℝ) : ℂ) * (star (Eg x) / (‖Eg x‖ : ℂ))
    else 0
  have hF_meas : Measurable F := by
    refine Measurable.ite Metric.isOpen_ball.measurableSet ?_ measurable_const
    refine Measurable.ite (measurableSet_eq_fun hEg_cont.measurable measurable_const) measurable_const ?_
    have hpow : Measurable (fun x : Space (d + 1) => ((‖Eg x‖ ^ (q.toReal - 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (hEg_cont.norm.rpow_const fun _ => Or.inr hq_sub1_pos.le).measurable
    have hdir : Measurable (fun x : Space (d + 1) => star (Eg x) / (‖Eg x‖ : ℂ)) :=
      (Complex.continuous_conj.measurable.comp hEg_cont.measurable).div
        (Complex.continuous_ofReal.measurable.comp hEg_cont.norm.measurable)
    exact hpow.mul hdir
  have hF_norm_mem : ∀ x ∈ Metric.ball (0 : Space (d + 1)) R, ‖F x‖ = ‖Eg x‖ ^ (q.toReal - 1) := by
    intro x hx
    dsimp [F]
    rw [if_pos hx]
    split_ifs with hz
    · simp [hz, Real.zero_rpow hq_sub1_pos.ne']
    · rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz), mul_one]
  have hF_zero_out : ∀ x ∉ Metric.ball (0 : Space (d + 1)) R, F x = 0 := by
    intro x hx; dsimp [F]; rw [if_neg hx]
  have hF_mul_Eg : ∀ x : Space (d + 1),
      F x * Eg x = Set.indicator (Metric.ball (0 : Space (d + 1)) R)
        (fun y => ((‖Eg y‖ ^ q.toReal : ℝ) : ℂ)) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space (d + 1)) R
    · rw [Set.indicator_of_mem hx]
      dsimp [F]
      rw [if_pos hx]
      split_ifs with hz
      · simp [hz, Real.zero_rpow hq_r_pos.ne']
      · have hnorm_pos : 0 < ‖Eg x‖ := norm_pos_iff.mpr hz
        have hnorm_ne : (‖Eg x‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm_pos.ne'
        calc ((‖Eg x‖ ^ (q.toReal - 1) : ℝ) : ℂ) * (star (Eg x) / (‖Eg x‖ : ℂ)) * Eg x
            = ((‖Eg x‖ ^ (q.toReal - 1) : ℝ) : ℂ) * ((star (Eg x) * Eg x) / (‖Eg x‖ : ℂ)) := by ring
          _ = ((‖Eg x‖ ^ (q.toReal - 1) : ℝ) : ℂ) * ((‖Eg x‖ : ℂ) ^ 2 / (‖Eg x‖ : ℂ)) := by
              rw [Complex.star_def, Complex.conj_mul']
          _ = ((‖Eg x‖ ^ (q.toReal - 1) : ℝ) : ℂ) * (‖Eg x‖ : ℂ) := by
              rw [sq, mul_div_cancel_right₀ _ hnorm_ne]
          _ = ((‖Eg x‖ ^ (q.toReal - 1) * ‖Eg x‖ : ℝ) : ℂ) := by push_cast; rfl
          _ = ((‖Eg x‖ ^ q.toReal : ℝ) : ℂ) := by
              congr 1
              rw [Real.rpow_sub_one hnorm_pos.ne', div_mul_cancel₀ _ hnorm_pos.ne']
    · rw [Set.indicator_of_notMem hx, hF_zero_out x hx, zero_mul]
  have hF_int_pair : ∫ x : Space (d + 1), F x * Eg x = (I : ℂ) := by
    simp_rw [hF_mul_Eg]
    rw [integral_indicator Metric.isOpen_ball.measurableSet]
    exact integral_ofReal
  have hF_enorm_pow : ∀ x : Space (d + 1),
      ‖F x‖ₑ ^ p.toReal =
        Set.indicator (Metric.ball (0 : Space (d + 1)) R) (fun y => ‖Eg y‖ₑ ^ q.toReal) x := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Space (d + 1)) R
    · rw [Set.indicator_of_mem hx, ← ofReal_norm, hF_norm_mem x hx,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_sub1_pos.le,
        ← ENNReal.rpow_mul, hpq.symm.sub_one_mul_conj, ofReal_norm]
    · rw [Set.indicator_of_notMem hx, hF_zero_out x hx, enorm_zero, ENNReal.zero_rpow_of_pos hp_r_pos]
  have hF_eLpNorm : eLpNorm F p volume = ENNReal.ofReal (I ^ (1 / p.toReal)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top.ne]
    simp_rw [hF_enorm_pow]
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet, hlhs_eq,
      ENNReal.ofReal_rpow_of_pos hI_pos]
  have hF_memLp : MemLp F p volume := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hF_eLpNorm]
    exact ENNReal.ofReal_lt_top
  have hF_int_norm : Integrable (fun x : Space (d + 1) => F x * Eg x) volume := by
    simp_rw [hF_mul_Eg]
    rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
    exact Complex.ofRealCLM.integrable_comp hI_int
  let b : ContDiffBump (0 : Space (d + 1)) := ⟨R, R + 1, hR_pos, by linarith⟩
  have hI_le_main : I ≤ C * I ^ (1 / p.toReal) := by
    let V : ℝ := (volume (Metric.ball (0 : Space (d + 1)) (R + 1))).toReal ^ (1 / q.toReal)
    have hV_nn : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hK_pos : 0 < C + M * V + 1 := by positivity
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let ε : ℝ := δ / (C + M * V + 1)
    have hε_pos : 0 < ε := div_pos hδ hK_pos
    have : Fact (1 ≤ p) := ⟨hp1.le⟩
    have hdense := SchwartzMap.denseRange_toLpCLM (E := Space (d + 1)) (F := ℂ) (p := p) (μ := volume) hp_top.ne
    obtain ⟨f₀, hf₀⟩ := Metric.mem_closure_range_iff.mp (hdense (hF_memLp.toLp F)) ε hε_pos
    have hf₀_dist : eLpNorm (fun x => (f₀ : Space (d + 1) → ℂ) x - F x) p volume ≤ ENNReal.ofReal ε := by
      have h1 : ‖f₀.toLp p volume - hF_memLp.toLp F‖ < ε := by
        rw [← dist_eq_norm, dist_comm]
        simpa [SchwartzMap.toLpCLM_apply] using hf₀
      have hsub : f₀.toLp p volume - hF_memLp.toLp F = ((f₀.memLp p volume).sub hF_memLp).toLp (⇑f₀ - F) := by
        exact (MemLp.toLp_sub (f₀.memLp p volume) hF_memLp).symm
      rw [hsub, Lp.norm_toLp] at h1
      have hlt_top : eLpNorm (⇑f₀ - F) p volume < ⊤ := ((f₀.memLp p volume).sub hF_memLp).eLpNorm_lt_top
      change eLpNorm (⇑f₀ - F) p volume ≤ ENNReal.ofReal ε
      rw [← ENNReal.ofReal_toReal hlt_top.ne]
      exact ENNReal.ofReal_le_ofReal h1.le
    let f_fun : Space (d + 1) → ℂ := fun x => (b x : ℂ) * f₀ x
    have hf_cs : HasCompactSupport f_fun := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Space (d + 1)) (R + 1)) fun x hx => ?_
      have hge : R + 1 ≤ dist x 0 := by
        rw [Metric.mem_closedBall, not_le] at hx
        exact hx.le
      have hb0 : b x = 0 := b.zero_of_le_dist hge
      simp [f_fun, hb0]
    have hf_cd : ContDiff ℝ ∞ f_fun :=
      (Complex.ofRealCLM.contDiff.comp (b.contDiff : ContDiff ℝ ∞ b)).mul (f₀.smooth ⊤)
    let f : SchwartzMap (Space (d + 1)) ℂ := hf_cs.toSchwartzMap hf_cd
    have hf_apply : ∀ x : Space (d + 1), f x = (b x : ℂ) * f₀ x := fun _ => rfl
    have hsub_pt : ∀ x : Space (d + 1), ‖f x - F x‖ ≤ ‖f₀ x - F x‖ := by
      intro x
      rw [hf_apply]
      by_cases hx : x ∈ Metric.ball (0 : Space (d + 1)) R
      · have hb1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
        simp [hb1]
      · rw [hF_zero_out x hx, sub_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg b.nonneg]
        calc b x * ‖f₀ x‖ ≤ 1 * ‖f₀ x‖ := by gcongr; exact b.le_one
          _ = ‖f₀ x‖ := one_mul _
    have hsub_zero_out : ∀ x ∉ Metric.ball (0 : Space (d + 1)) (R + 1), f x - F x = 0 := by
      intro x hx
      have hge : R + 1 ≤ dist x 0 := by
        rw [Metric.mem_ball, not_lt] at hx; exact hx
      have hb0 : b x = 0 := b.zero_of_le_dist hge
      have hxR : x ∉ Metric.ball (0 : Space (d + 1)) R := by
        rw [Metric.mem_ball, not_lt]; linarith
      simp [hf_apply, hb0, hF_zero_out x hxR]
    have hf_sub_Lp : eLpNorm (fun x => f x - F x) p volume ≤ ENNReal.ofReal ε := by
      calc eLpNorm (fun x => f x - F x) p volume
          ≤ eLpNorm (fun x => f₀ x - F x) p volume :=
            eLpNorm_mono fun x => hsub_pt x
        _ ≤ ENNReal.ofReal ε := hf₀_dist
    have hf_Lp : eLpNorm (f : Space (d + 1) → ℂ) p volume ≤ ENNReal.ofReal (I ^ (1 / p.toReal) + ε) := by
      have heq_fn : (f : Space (d + 1) → ℂ) = F + fun x => f x - F x := by ext x; simp
      rw [heq_fn]
      calc eLpNorm (F + fun x => f x - F x) p volume
          ≤ eLpNorm F p volume + eLpNorm (fun x => f x - F x) p volume :=
            eLpNorm_add_le hF_meas.aestronglyMeasurable
              (f.continuous.aestronglyMeasurable.sub hF_meas.aestronglyMeasurable) hp1.le
        _ ≤ ENNReal.ofReal (I ^ (1 / p.toReal)) + ENNReal.ofReal ε := by
            rw [hF_eLpNorm]; exact add_le_add le_rfl hf_sub_Lp
        _ = ENNReal.ofReal (I ^ (1 / p.toReal) + ε) :=
            (ENNReal.ofReal_add (Real.rpow_nonneg hI_nn _) hε_pos.le).symm
    have hf_pair_le : ‖∫ x : Space (d + 1), f x * Eg x‖ ≤ C * (I ^ (1 / p.toReal) + ε) := by
      rw [fubini_pairing hφ hg_meas hg_le f]
      have hFf_int_ball : IntegrableOn (fun u : Space d => ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖)
          (Metric.ball (0 : Space d) (1 / 2)) volume := by
        have hcont_Ff : Continuous (𝓕 (f : Space (d + 1) → ℂ)) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
            (continuous_inner (𝕜 := ℝ)) f.integrable
        have hbd : ∀ u ∈ Metric.ball (0 : Space d) (1 / 2),
            ‖‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖‖ ≤ ∫ x : Space (d + 1), ‖f x‖ := by
          intro u _
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
            (innerₗ (Space (d + 1))) (f : Space (d + 1) → ℂ) (graphPt φ u)
        have hmeas_norm : AEStronglyMeasurable
            (fun u : Space d => ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖)
            (volume.restrict (Metric.ball (0 : Space d) (1 / 2))) :=
          ((continuous_norm.comp hcont_Ff).continuousOn.comp (continuousOn_graphPt hφ)
            (fun _ _ => Set.mem_univ _)).aestronglyMeasurable Metric.isOpen_ball.measurableSet
        have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space d) (1 / 2))) :=
          ⟨by simp [measure_ball_lt_top]⟩
        exact Integrable.of_bound hmeas_norm (∫ x : Space (d + 1), ‖f x‖)
          ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr (Filter.Eventually.of_forall hbd))
      have hnorm_le_int : ‖∫ u in Metric.ball (0 : Space d) (1 / 2),
            g u * 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ ≤
          ∫ u in Metric.ball (0 : Space d) (1 / 2), ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ := by
        calc ‖∫ u in Metric.ball (0 : Space d) (1 / 2),
                g u * 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖
            ≤ ∫ u in Metric.ball (0 : Space d) (1 / 2),
                ‖g u * 𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ u in Metric.ball (0 : Space d) (1 / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                hFf_int_ball ?_
              filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with u hu
              rw [norm_mul]
              calc ‖g u‖ * ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖
                  ≤ 1 * ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ := by gcongr; exact hg_le u hu
                _ = ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ := one_mul _
      have hint_le_rhs : ENNReal.ofReal (∫ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖) ≤
          ENNReal.ofReal (C * (I ^ (1 / p.toReal) + ε)) := by
        calc ENNReal.ofReal (∫ u in Metric.ball (0 : Space d) (1 / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖)
            = ∫⁻ u in Metric.ball (0 : Space d) (1 / 2),
                ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ₑ := by
              rw [ofReal_integral_eq_lintegral_ofReal hFf_int_ball
                (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
              refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun u _ => ?_
              exact ofReal_norm _
          _ ≤ ENNReal.ofReal C * eLpNorm (f : Space (d + 1) → ℂ) p volume := hrest f
          _ ≤ ENNReal.ofReal C * ENNReal.ofReal (I ^ (1 / p.toReal) + ε) := by gcongr
          _ = ENNReal.ofReal (C * (I ^ (1 / p.toReal) + ε)) :=
              (ENNReal.ofReal_mul hC_pos.le).symm
      have hint_le_real : ∫ u in Metric.ball (0 : Space d) (1 / 2),
            ‖𝓕 (f : Space (d + 1) → ℂ) (graphPt φ u)‖ ≤
          C * (I ^ (1 / p.toReal) + ε) :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le (by positivity))).mp hint_le_rhs
      exact hnorm_le_int.trans hint_le_real
    have hsub_L1 : ∫ x : Space (d + 1), ‖f x - F x‖ ≤ V * ε := by
      let μR1 : Measure (Space (d + 1)) := volume.restrict (Metric.ball (0 : Space (d + 1)) (R + 1))
      have hμR1_lt : μR1 Set.univ < ⊤ := by simp [μR1, measure_ball_lt_top]
      have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μR1) hp1.le
        ((f.continuous.aestronglyMeasurable.sub hF_meas.aestronglyMeasurable).restrict)
      rw [eLpNorm_one_eq_lintegral_enorm] at h1
      have hα_eq : 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal = 1 / q.toReal := by
        simp only [ENNReal.toReal_one, div_one, one_div]
        exact hpq.one_sub_inv
      rw [hα_eq] at h1
      have hsub_Lp_R1 : eLpNorm (fun x => f x - F x) p μR1 ≤ ENNReal.ofReal ε :=
        (eLpNorm_restrict_le _ _ _ _).trans hf_sub_Lp
      have hμ_rpow : μR1 Set.univ ^ (1 / q.toReal) = ENNReal.ofReal V := by
        dsimp [μR1]
        rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal (measure_ball_lt_top.ne),
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
      have hlint_sub : ∫⁻ x : Space (d + 1), ‖f x - F x‖ₑ ≤ ENNReal.ofReal (V * ε) := by
        have heq_ind : ∫⁻ x : Space (d + 1), ‖f x - F x‖ₑ =
            ∫⁻ x in Metric.ball (0 : Space (d + 1)) (R + 1), ‖f x - F x‖ₑ := by
          rw [← lintegral_indicator Metric.isOpen_ball.measurableSet]
          refine lintegral_congr fun x => ?_
          by_cases hx : x ∈ Metric.ball (0 : Space (d + 1)) (R + 1)
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, hsub_zero_out x hx, enorm_zero]
        rw [heq_ind]
        calc ∫⁻ x in Metric.ball (0 : Space (d + 1)) (R + 1), ‖f x - F x‖ₑ
            ≤ eLpNorm (fun x => f x - F x) p μR1 * μR1 Set.univ ^ (1 / q.toReal) := h1
          _ ≤ ENNReal.ofReal ε * ENNReal.ofReal V := by rw [hμ_rpow]; gcongr
          _ = ENNReal.ofReal (V * ε) := by rw [mul_comm, ENNReal.ofReal_mul hV_nn]
      have hsub_int : Integrable (fun x : Space (d + 1) => ‖f x - F x‖) volume := by
        refine ⟨(f.continuous.aestronglyMeasurable.sub hF_meas.aestronglyMeasurable).norm, ?_⟩
        rw [HasFiniteIntegral]
        calc ∫⁻ x : Space (d + 1), ‖‖f x - F x‖‖ₑ = ∫⁻ x : Space (d + 1), ‖f x - F x‖ₑ := by
              simp [enorm_norm]
          _ ≤ ENNReal.ofReal (V * ε) := hlint_sub
          _ < ⊤ := ENNReal.ofReal_lt_top
      have hofReal_le : ENNReal.ofReal (∫ x : Space (d + 1), ‖f x - F x‖) ≤ ENNReal.ofReal (V * ε) := by
        rw [ofReal_integral_eq_lintegral_ofReal hsub_int (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
        calc ∫⁻ x : Space (d + 1), ENNReal.ofReal ‖f x - F x‖
            = ∫⁻ x : Space (d + 1), ‖f x - F x‖ₑ := lintegral_congr fun x => ofReal_norm _
          _ ≤ ENNReal.ofReal (V * ε) := hlint_sub
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hV_nn hε_pos.le)).mp hofReal_le
    have hf_mul_Eg_int : Integrable (fun x : Space (d + 1) => f x * Eg x) volume := by
      have hdom : Integrable (fun x : Space (d + 1) => ‖f x‖ * M) volume := f.integrable.norm.mul_const M
      refine hdom.mono' (f.continuous.aestronglyMeasurable.mul hEg_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hEg_le x) (norm_nonneg _)
    have hdiff_pair_le : ‖∫ x : Space (d + 1), (F x - f x) * Eg x‖ ≤ M * (V * ε) := by
      have hsub_int : Integrable (fun x : Space (d + 1) => ‖f x - F x‖) volume := by
        have h1 : Integrable (fun x : Space (d + 1) => F x) volume := by
          have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space (d + 1)) R)) :=
            ⟨by simp [measure_ball_lt_top]⟩
          have hF_ind : F = Set.indicator (Metric.ball (0 : Space (d + 1)) R) F := by
            ext x; by_cases hx : x ∈ Metric.ball (0 : Space (d + 1)) R
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_notMem hx, hF_zero_out x hx]
          rw [hF_ind, integrable_indicator_iff Metric.isOpen_ball.measurableSet]
          refine Integrable.of_bound hF_meas.aestronglyMeasurable (M ^ (q.toReal - 1)) ?_
          filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
          rw [hF_norm_mem x hx]
          exact Real.rpow_le_rpow (norm_nonneg _) (hEg_le x) hq_sub1_pos.le
        exact (f.integrable.sub h1).norm
      calc ‖∫ x : Space (d + 1), (F x - f x) * Eg x‖
          ≤ ∫ x : Space (d + 1), ‖(F x - f x) * Eg x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : Space (d + 1), M * ‖f x - F x‖ := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hsub_int.const_mul M) (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [norm_mul, norm_sub_rev, mul_comm]
            exact mul_le_mul_of_nonneg_right (hEg_le x) (norm_nonneg _)
        _ = M * ∫ x : Space (d + 1), ‖f x - F x‖ := integral_const_mul _ _
        _ ≤ M * (V * ε) := by gcongr
    have hI_tri : I ≤ ‖∫ x : Space (d + 1), f x * Eg x‖ + ‖∫ x : Space (d + 1), (F x - f x) * Eg x‖ := by
      have hI_norm : I = ‖∫ x : Space (d + 1), F x * Eg x‖ := by
        rw [hF_int_pair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI_nn]
      rw [hI_norm]
      have hsplit : (∫ x : Space (d + 1), F x * Eg x) =
          (∫ x : Space (d + 1), f x * Eg x) + ∫ x : Space (d + 1), (F x - f x) * Eg x := by
        rw [← integral_add hf_mul_Eg_int]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          ring
        · have heq : (fun x : Space (d + 1) => (F x - f x) * Eg x) =
              fun x => F x * Eg x - f x * Eg x := by ext x; ring
          rw [heq]
          exact hF_int_norm.sub hf_mul_Eg_int
      rw [hsplit]
      exact norm_add_le _ _
    have hε_bound : (C + M * V) * ε ≤ δ := by
      dsimp [ε]
      rw [mul_div_assoc', div_le_iff₀ hK_pos]
      nlinarith
    linarith
  have hI_q : I ^ (1 / q.toReal) ≤ C := by
    have hpow_split : I = I ^ (1 / q.toReal) * I ^ (1 / p.toReal) := by
      rw [← Real.rpow_add hI_pos]
      have hsum : 1 / q.toReal + 1 / p.toReal = 1 := by
        rw [one_div, one_div, add_comm]
        exact hpq.inv_add_inv_eq_one
      rw [hsum, Real.rpow_one]
    have hpos_p : 0 < I ^ (1 / p.toReal) := Real.rpow_pos_of_pos hI_pos _
    have hstep : I ^ (1 / q.toReal) * I ^ (1 / p.toReal) ≤ C * I ^ (1 / p.toReal) :=
      hpow_split.symm.trans_le hI_le_main
    exact le_of_mul_le_mul_right hstep hpos_p
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hI_q hq_r_pos.le
  rw [← Real.rpow_mul hI_nn, one_div_mul_cancel hq_r_pos.ne', Real.rpow_one] at hpow
  exact hpow

end OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1

open OMA.S_mo_294500 MeasureTheory Metric Set Filter
open OMA.P_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1
open scoped ContDiff ENNReal RealInnerProductSpace FourierTransform Topology

theorem OMA.solution :
    OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro d _hd p q hp1 hp_top hpq hq_top φ hφ C hC_pos hrest g hg_meas hg_le
  have hq0 : q ≠ 0 := by
    intro h0
    have := hpq.symm.pos
    rw [h0, ENNReal.toReal_zero] at this
    linarith
  have hq_r_pos : 0 < q.toReal := hpq.symm.pos
  classical
  let Eg : Space (d + 1) → ℂ := fun x =>
    ∫ u in Metric.ball (0 : Space d) (1 / 2),
      (Real.fourierChar (-⟪x, graphPt φ u⟫) : ℂ) * g u
  have hEg_cont : Continuous Eg := continuous_extOp hφ hg_meas hg_le
  let fn : ℕ → Space (d + 1) → ℝ≥0∞ := fun n =>
    Set.indicator (Metric.ball (0 : Space (d + 1)) ((n : ℝ) + 1)) (fun x => ‖Eg x‖ₑ ^ q.toReal)
  have hfn_meas : ∀ n : ℕ, AEMeasurable (fn n) volume := fun n =>
    ((continuous_enorm.comp hEg_cont).measurable.pow_const q.toReal).indicator
      Metric.isOpen_ball.measurableSet |>.aemeasurable
  have hfn_mono : ∀ᵐ x ∂(volume : Measure (Space (d + 1))), Monotone (fun n : ℕ => fn n x) := by
    refine Filter.Eventually.of_forall fun x m n hmn => ?_
    have hsub : Metric.ball (0 : Space (d + 1)) ((m : ℝ) + 1) ⊆
        Metric.ball (0 : Space (d + 1)) ((n : ℝ) + 1) :=
      Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact Set.indicator_le_indicator_of_subset hsub (fun _ => bot_le) x
  have hfn_tendsto : ∀ᵐ x ∂(volume : Measure (Space (d + 1))),
      Tendsto (fun n : ℕ => fn n x) atTop (nhds (‖Eg x‖ₑ ^ q.toReal)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hx : x ∈ Metric.ball (0 : Space (d + 1)) ((n : ℝ) + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hNr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    dsimp [fn]
    exact (Set.indicator_of_mem hx (fun y => ‖Eg y‖ₑ ^ q.toReal)).symm
  have hmct := lintegral_tendsto_of_tendsto_of_monotone hfn_meas hfn_mono hfn_tendsto
  have hfn_bound : ∀ n : ℕ, ∫⁻ x : Space (d + 1), fn n x ≤ ENNReal.ofReal (C ^ q.toReal) := by
    intro n
    dsimp [fn]
    rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    exact ball_bound_of_rest hp1 hp_top hpq hq_top hφ hC_pos hrest hg_meas hg_le
      (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  have hglobal : ∫⁻ x : Space (d + 1), ‖Eg x‖ₑ ^ q.toReal ≤ ENNReal.ofReal (C ^ q.toReal) :=
    le_of_tendsto hmct (Filter.Eventually.of_forall hfn_bound)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq_top.ne]
  calc (∫⁻ x : Space (d + 1), ‖Eg x‖ₑ ^ q.toReal) ^ (1 / q.toReal)
      ≤ (ENNReal.ofReal (C ^ q.toReal)) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hglobal (by positivity)
    _ = ENNReal.ofReal ((C ^ q.toReal) ^ (1 / q.toReal)) :=
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hC_pos _)
    _ = ENNReal.ofReal C := by
        rw [← Real.rpow_mul hC_pos.le, mul_one_div_cancel hq_r_pos.ne', Real.rpow_one]
