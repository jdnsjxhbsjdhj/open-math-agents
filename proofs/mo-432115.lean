import OMAStatements.S_mo_432115
import Mathlib

namespace OMA_Helpers
open MeasureTheory OMA.S_mo_432115

lemma melnikov (z w u : ℂ) (h1 : z ≠ w) (h2 : z ≠ u) (h3 : w ≠ u) :
    term z w u + term z u w + term w z u + term w u z + term u z w + term u w z
      = ((menger z w u ^ 2 : ℝ) : ℂ) := by
  obtain ⟨a, rfl⟩ : ∃ a, w = z + a := ⟨w - z, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, u = z + b := ⟨u - z, by ring⟩
  have ha : a ≠ 0 := by rintro rfl; simp at h1
  have hb : b ≠ 0 := by rintro rfl; simp at h2
  have hab : a - b ≠ 0 := by
    intro h; apply h3; rw [sub_eq_zero.mp h]
  have hm : ((menger z (z + a) (z + b) ^ 2 : ℝ) : ℂ)
      = -(a * (starRingEnd ℂ) b - (starRingEnd ℂ) a * b) ^ 2 /
        ((a * (starRingEnd ℂ) a) * (b * (starRingEnd ℂ) b)
          * ((a - b) * ((starRingEnd ℂ) a - (starRingEnd ℂ) b))) := by
    have e1 : a * (starRingEnd ℂ) b - (starRingEnd ℂ) a * b
        = ((2 * (a * (starRingEnd ℂ) b).im : ℝ) : ℂ) * Complex.I := by
      have := Complex.sub_conj (a * (starRingEnd ℂ) b)
      simpa using this
    rw [← map_sub, Complex.mul_conj', Complex.mul_conj', Complex.mul_conj', e1]
    unfold menger
    have e2 : z + a - z = a := by ring
    have e3 : z + b - z = b := by ring
    have e4 : z + a - (z + b) = a - b := by ring
    rw [e2, e3, e4, div_pow, mul_pow, sq_abs, mul_pow _ Complex.I, Complex.I_sq]
    push_cast
    ring
  rw [hm]
  have ha' : (starRingEnd ℂ) a ≠ 0 := by simpa using ha
  have hb' : (starRingEnd ℂ) b ≠ 0 := by simpa using hb
  have hab' : (starRingEnd ℂ) a - (starRingEnd ℂ) b ≠ 0 := by
    rw [← map_sub]; exact (map_ne_zero _).mpr hab
  have t1 : term z (z + a) (z + b) = (a * (starRingEnd ℂ) b)⁻¹ := by
    unfold term; congr 2 <;> simp
  have t2 : term z (z + b) (z + a) = (b * (starRingEnd ℂ) a)⁻¹ := by
    unfold term; congr 2 <;> simp
  have t3 : term (z + a) z (z + b) = (a * ((starRingEnd ℂ) a - (starRingEnd ℂ) b))⁻¹ := by
    unfold term; congr 1; simp only [map_sub, map_add]; ring
  have t4 : term (z + a) (z + b) z = ((a - b) * (starRingEnd ℂ) a)⁻¹ := by
    unfold term; congr 1; simp only [map_sub, map_add]; ring
  have t5 : term (z + b) z (z + a) = -(b * ((starRingEnd ℂ) a - (starRingEnd ℂ) b))⁻¹ := by
    unfold term; rw [← inv_neg]; congr 1; simp only [map_sub, map_add]; ring
  have t6 : term (z + b) (z + a) z = -((a - b) * (starRingEnd ℂ) b)⁻¹ := by
    unfold term; rw [← inv_neg]; congr 1; simp only [map_sub, map_add]; ring
  rw [t1, t2, t3, t4, t5, t6]
  field_simp
  ring

noncomputable def hh (ε : ℝ) (z w : ℂ) : ℝ := if ε < ‖w - z‖ then (‖w - z‖ ^ 2)⁻¹ else 0

lemma hh_nonneg (ε : ℝ) (z w : ℂ) : 0 ≤ hh ε z w := by
  unfold hh; split_ifs <;> positivity

lemma hh_le (ε : ℝ) (hε : 0 < ε) (z w : ℂ) : hh ε z w ≤ (ε ^ 2)⁻¹ := by
  unfold hh; split_ifs
  · gcongr
  · positivity

lemma ms (ε : ℝ) (z : ℂ) : MeasurableSet {w : ℂ | ε < ‖w - z‖} :=
  measurableSet_lt measurable_const (by fun_prop)

lemma hh_int (μ : Measure ℂ) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε) (z : ℂ) :
    Integrable (hh ε z) μ := by
  refine Integrable.of_bound (C := (ε ^ 2)⁻¹) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold hh
    exact Measurable.ite (ms ε z) (by fun_prop) (by fun_prop)
  · refine Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_of_nonneg (hh_nonneg _ _ _)]
    exact hh_le ε hε z w

lemma hh_bound (μ : Measure ℂ) [IsFiniteMeasure μ] (C : ℝ)
    (hC : ∀ (z : ℂ) (r : ℝ), 0 < r → μ.real (Metric.closedBall z r) ≤ C * r) (z : ℂ) (N : ℕ) :
    ∀ ε : ℝ, 0 < ε →
      ∫ w, hh ε z w ∂μ ≤ 4 * C / ε + μ.real Set.univ * (ε ^ 2)⁻¹ * (1 / 4) ^ N := by
  have hC0 : 0 ≤ C := by
    have := hC z 1 one_pos
    have h2 : 0 ≤ μ.real (Metric.closedBall z 1) := measureReal_nonneg
    linarith
  induction N with
  | zero =>
    intro ε hε
    have h1 : ∫ w, hh ε z w ∂μ ≤ ∫ w, (ε ^ 2)⁻¹ ∂μ :=
      integral_mono (hh_int μ ε hε z) (integrable_const _) (hh_le ε hε z)
    rw [integral_const, smul_eq_mul] at h1
    have : 0 ≤ 4 * C / ε := by positivity
    simp only [pow_zero, mul_one]
    linarith
  | succ N ih =>
    intro ε hε
    have h2 := ih (2 * ε) (by positivity)
    have hi : Integrable ((Metric.closedBall z (2 * ε)).indicator fun _ => (ε ^ 2)⁻¹) μ :=
      (integrable_const _).indicator Metric.isClosed_closedBall.measurableSet
    have h1 : ∫ w, hh ε z w ∂μ ≤ ∫ w, (hh (2 * ε) z w
        + (Metric.closedBall z (2 * ε)).indicator (fun _ => (ε ^ 2)⁻¹) w) ∂μ := by
      refine integral_mono (hh_int μ ε hε z) ((hh_int μ _ (by positivity) z).add hi) fun w => ?_
      dsimp only
      by_cases hw : ‖w - z‖ ≤ 2 * ε
      · rw [Set.indicator_of_mem (by simpa [dist_eq_norm] using hw)]
        have := hh_le ε hε z w
        have := hh_nonneg (2 * ε) z w
        linarith
      · rw [Set.indicator_of_notMem (by simpa [dist_eq_norm] using hw)]
        push Not at hw
        unfold hh
        rw [if_pos hw, if_pos (by linarith)]
        simp
    rw [integral_add (hh_int μ _ (by positivity) z) hi,
      integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul] at h1
    have h3 := mul_le_mul_of_nonneg_right (hC z (2 * ε) (by positivity))
      (by positivity : 0 ≤ (ε ^ 2)⁻¹)
    have e : 4 * C / (2 * ε) + μ.real Set.univ * ((2 * ε) ^ 2)⁻¹ * (1 / 4) ^ N
        + C * (2 * ε) * (ε ^ 2)⁻¹
        = 4 * C / ε + μ.real Set.univ * (ε ^ 2)⁻¹ * (1 / 4) ^ (N + 1) := by
      rw [pow_succ]
      field_simp
      ring
    linarith

lemma hh_bound' (μ : Measure ℂ) [IsFiniteMeasure μ] (C : ℝ)
    (hC : ∀ (z : ℂ) (r : ℝ), 0 < r → μ.real (Metric.closedBall z r) ≤ C * r) (z : ℂ)
    (ε : ℝ) (hε : 0 < ε) : ∫ w, hh ε z w ∂μ ≤ 4 * C / ε := by
  have h : Filter.Tendsto (fun N : ℕ => 4 * C / ε + μ.real Set.univ * (ε ^ 2)⁻¹ * (1 / 4 : ℝ) ^ N)
      Filter.atTop (nhds (4 * C / ε + μ.real Set.univ * (ε ^ 2)⁻¹ * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add _
  rw [mul_zero, add_zero] at h
  exact ge_of_tendsto' h fun N => hh_bound μ C hC z N ε hε

noncomputable def Fs (ε : ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  if ε < ‖p.2.1 - p.1‖ ∧ ε < ‖p.2.2 - p.1‖ ∧ ε < ‖p.2.1 - p.2.2‖ then term p.1 p.2.1 p.2.2 else 0

noncomputable def Gs (ε : ℝ) (p : ℂ × ℂ × ℂ) : ℂ :=
  if ε < ‖p.2.1 - p.1‖ ∧ ε < ‖p.2.2 - p.1‖ then term p.1 p.2.1 p.2.2 else 0

lemma m1 (ε : ℝ) : MeasurableSet {p : ℂ × ℂ × ℂ | ε < ‖p.2.1 - p.1‖} :=
  measurableSet_lt measurable_const (by fun_prop)
lemma m2 (ε : ℝ) : MeasurableSet {p : ℂ × ℂ × ℂ | ε < ‖p.2.2 - p.1‖} :=
  measurableSet_lt measurable_const (by fun_prop)
lemma m3 (ε : ℝ) : MeasurableSet {p : ℂ × ℂ × ℂ | ε < ‖p.2.1 - p.2.2‖} :=
  measurableSet_lt measurable_const (by fun_prop)

lemma term_meas : Measurable fun p : ℂ × ℂ × ℂ => term p.1 p.2.1 p.2.2 := by
  unfold term
  apply Measurable.inv
  apply Continuous.measurable
  have := Complex.continuous_conj
  fun_prop

lemma norm_term (z w u : ℂ) : ‖term z w u‖ = (‖w - z‖ * ‖u - z‖)⁻¹ := by
  unfold term
  rw [norm_inv, norm_mul, RCLike.norm_conj]

lemma term_bd (ε : ℝ) (hε : 0 < ε) (z w u : ℂ) (h1 : ε < ‖w - z‖) (h2 : ε < ‖u - z‖) :
    ‖term z w u‖ ≤ (ε * ε)⁻¹ := by
  rw [norm_term]; gcongr

lemma Fs_int (μ : Measure ℂ) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    Integrable (Fs ε) (μ.prod (μ.prod μ)) := by
  refine Integrable.of_bound (C := (ε * ε)⁻¹) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Fs
    exact Measurable.ite ((m1 ε).inter ((m2 ε).inter (m3 ε))) term_meas measurable_const
  · refine Filter.Eventually.of_forall fun p => ?_
    unfold Fs
    split_ifs with h
    · exact term_bd ε hε _ _ _ h.1 h.2.1
    · rw [norm_zero]; positivity

lemma Gs_int (μ : Measure ℂ) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    Integrable (Gs ε) (μ.prod (μ.prod μ)) := by
  refine Integrable.of_bound (C := (ε * ε)⁻¹) ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Gs
    exact Measurable.ite ((m1 ε).inter (m2 ε)) term_meas measurable_const
  · refine Filter.Eventually.of_forall fun p => ?_
    unfold Gs
    split_ifs with h
    · exact term_bd ε hε _ _ _ h.1 h.2
    · rw [norm_zero]; positivity

lemma iter (μ : Measure ℂ) [IsFiniteMeasure μ] (F : ℂ × ℂ × ℂ → ℂ)
    (hF : Integrable F (μ.prod (μ.prod μ))) :
    ∫ p, F p ∂(μ.prod (μ.prod μ)) = ∫ z, ∫ w, ∫ u, F (z, w, u) ∂μ ∂μ ∂μ := by
  rw [integral_prod _ hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with z hz
  exact integral_prod _ hz

lemma s1 (μ : Measure ℂ) [IsFiniteMeasure μ] :
    MeasurePreserving (fun p : ℂ × ℂ × ℂ => (p.1, p.2.2, p.2.1))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  (MeasurePreserving.id μ).prod Measure.measurePreserving_swap

lemma s2 (μ : Measure ℂ) [IsFiniteMeasure μ] :
    MeasurePreserving (fun p : ℂ × ℂ × ℂ => (p.2.1, p.1, p.2.2))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
  ((measurePreserving_prodAssoc μ μ μ).comp
    ((Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id μ))).comp
    ((measurePreserving_prodAssoc μ μ μ).symm)

lemma mp_int {ν : Measure (ℂ × ℂ × ℂ)} {f : ℂ × ℂ × ℂ → ℂ × ℂ × ℂ} (hf : MeasurePreserving f ν ν)
    {F : ℂ × ℂ × ℂ → ℂ} (hF : Integrable F ν) :
    Integrable (fun p => F (f p)) ν ∧ ∫ p, F (f p) ∂ν = ∫ p, F p ∂ν := by
  refine ⟨hf.integrable_comp_of_integrable hF, ?_⟩
  have h := integral_map (μ := ν) hf.measurable.aemeasurable (f := F)
    (by rw [hf.map_eq]; exact hF.aestronglyMeasurable)
  rw [hf.map_eq] at h
  exact h.symm

lemma add_int {ν : Measure (ℂ × ℂ × ℂ)} {F G : ℂ × ℂ × ℂ → ℂ} (hF : Integrable F ν)
    (hG : Integrable G ν) : Integrable (fun p => F p + G p) ν := hF.add hG

lemma curv (μ : Measure ℂ) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ((curvature μ ε : ℝ) : ℂ) = 6 * ∫ p, Fs ε p ∂(μ.prod (μ.prod μ)) := by
  have i0 := Fs_int μ ε hε
  obtain ⟨i1, e1⟩ := mp_int (s1 μ) i0
  obtain ⟨i2, e2⟩ := mp_int (s2 μ) i0
  obtain ⟨i3, e3⟩ := mp_int (s2 μ) i1
  obtain ⟨i4, e4⟩ := mp_int (s1 μ) i2
  obtain ⟨i5, e5⟩ := mp_int (s1 μ) i3
  dsimp only at i1 i2 i3 i4 i5 e1 e2 e3 e4 e5
  have j1 := add_int i0 i1
  have j2 := add_int j1 i2
  have j3 := add_int j2 i3
  have j4 := add_int j3 i4
  have j5 := add_int j4 i5
  have key : ∫ p, (Fs ε p + Fs ε (p.1, p.2.2, p.2.1) + Fs ε (p.2.1, p.1, p.2.2)
      + Fs ε (p.2.1, p.2.2, p.1) + Fs ε (p.2.2, p.1, p.2.1) + Fs ε (p.2.2, p.2.1, p.1))
        ∂(μ.prod (μ.prod μ)) = 6 * ∫ p, Fs ε p ∂(μ.prod (μ.prod μ)) := by
    rw [integral_add j4 i5, integral_add j3 i4, integral_add j2 i3,
      integral_add j1 i2, integral_add i0 i1]
    linear_combination e1 + e2 + (e3 + e1) + (e4 + e2) + (e5 + e3 + e1)
  rw [← key, iter μ _ j5]
  unfold curvature
  simp only [← integral_complex_ofReal]
  congr 1; ext z; congr 1; ext w; congr 1; ext u
  unfold Fs
  dsimp only
  rw [norm_sub_rev z w, norm_sub_rev u w, norm_sub_rev z u]
  by_cases h : ε < ‖w - z‖ ∧ ε < ‖u - z‖ ∧ ε < ‖w - u‖
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [h1, h2, h3, and_self, if_true]
    refine (melnikov z w u ?_ ?_ ?_).symm
    · rintro rfl; simp at h1; linarith
    · rintro rfl; simp at h2; linarith
    · rintro rfl; simp at h3; linarith
  · rw [if_neg h, if_neg h, if_neg (by tauto), if_neg (by tauto), if_neg (by tauto),
      if_neg (by tauto), if_neg (by tauto)]
    simp

lemma cauchy (μ : Measure ℂ) [IsFiniteMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ((∫ z, ‖truncCauchy μ ε z‖ ^ 2 ∂μ : ℝ) : ℂ) = ∫ p, Gs ε p ∂(μ.prod (μ.prod μ)) := by
  rw [iter μ _ (Gs_int μ ε hε), ← integral_complex_ofReal]
  congr 1; ext z
  have hT : truncCauchy μ ε z = ∫ w, (if ε < ‖w - z‖ then (w - z)⁻¹ else 0) ∂μ := by
    unfold truncCauchy
    rw [← integral_indicator (ms ε z)]
    rfl
  push_cast
  rw [← Complex.mul_conj', hT, ← integral_conj, ← integral_mul_const]
  congr 1; ext w
  rw [← integral_const_mul]
  congr 1; ext u
  unfold Gs term
  dsimp only
  by_cases h1 : ε < ‖w - z‖ <;> by_cases h2 : ε < ‖u - z‖ <;> simp [h1, h2, mul_comm]

lemma part2 (μ : Measure ℂ) [IsFiniteMeasure μ] (C : ℝ)
    (hC : ∀ (z : ℂ) (r : ℝ), 0 < r → μ.real (Metric.closedBall z r) ≤ C * r)
    (ε : ℝ) (hε : 0 < ε) :
    |∫ z, ‖truncCauchy μ ε z‖ ^ 2 ∂μ - curvature μ ε / 6| ≤ 8 * C ^ 2 * μ.real Set.univ := by
  have hC0 : 0 ≤ C := by
    have := hC 0 1 one_pos
    have h2 : 0 ≤ μ.real (Metric.closedBall (0:ℂ) 1) := measureReal_nonneg
    linarith
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    cauchy μ ε hε, curv μ ε hε, Complex.ofReal_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (6:ℂ) ≠ 0),
    ← integral_sub (Gs_int μ ε hε) (Fs_int μ ε hε),
    iter μ (fun p => Gs ε p - Fs ε p) ((Gs_int μ ε hε).sub (Fs_int μ ε hε))]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)
  have hb : ∫ w, 2 * (C * ε) * hh ε z w ∂μ ≤ 8 * C ^ 2 := by
    rw [integral_const_mul]
    calc 2 * (C * ε) * ∫ w, hh ε z w ∂μ ≤ 2 * (C * ε) * (4 * C / ε) := by
          gcongr; exact hh_bound' μ C hC z ε hε
      _ = 8 * C ^ 2 := by field_simp; ring
  refine le_trans (norm_integral_le_of_norm_le ((hh_int μ ε hε z).const_mul _)
    (Filter.Eventually.of_forall fun w => ?_)) hb
  have hi : Integrable ((Metric.closedBall w ε).indicator fun _ => 2 * hh ε z w) μ :=
      (integrable_const _).indicator Metric.isClosed_closedBall.measurableSet
  refine le_trans (norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall fun u => ?_)) ?_
  · have hn : 0 ≤ (Metric.closedBall w ε).indicator (fun _ => 2 * hh ε z w) u :=
      Set.indicator_nonneg (fun _ _ => by have := hh_nonneg ε z w; positivity) _
    unfold Gs Fs
    dsimp only
    by_cases h1 : ε < ‖w - z‖
    swap
    · simpa only [h1, false_and, if_false, sub_zero, norm_zero] using hn
    by_cases h2 : ε < ‖u - z‖
    swap
    · simpa only [h2, false_and, and_false, if_false, sub_zero, norm_zero] using hn
    by_cases h3 : ε < ‖w - u‖
    · simpa only [h1, h2, h3, and_self, if_true, sub_self, norm_zero] using hn
    have h3' : ‖u - w‖ ≤ ε := by rw [norm_sub_rev]; exact not_lt.mp h3
    rw [Set.indicator_of_mem (by simpa [dist_eq_norm] using h3')]
    simp only [h1, h2, h3, and_self, and_false, if_true, if_false, sub_zero]
    rw [norm_term, hh, if_pos h1]
    have h4 : ‖w - z‖ ≤ 2 * ‖u - z‖ := by
      have := norm_add_le (w - u) (u - z)
      rw [sub_add_sub_cancel] at this
      linarith [not_lt.mp h3]
    have p1 : 0 < ‖w - z‖ := by linarith
    have p2 : 0 < ‖u - z‖ := by linarith
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul]
    have := mul_le_mul_of_nonneg_right (hC w ε hε) (hh_nonneg ε z w)
    linarith

lemma part3 (A : ℝ → ℝ) (K : NNReal) (hA : LipschitzWith K A) (a b : ℝ) (hab : a ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    |∫ z, ‖truncCauchy (graphMeasure A a b) ε z‖ ^ 2 ∂(graphMeasure A a b)
      - curvature (graphMeasure A a b) ε / 6| ≤ 32 * (b - a) := by
  have hc := hA.continuous
  have hm : Measurable fun x : ℝ => (x : ℂ) + (A x : ℂ) * Complex.I :=
    Continuous.measurable (by fun_prop)
  haveI : IsFiniteMeasure (graphMeasure A a b) := by unfold graphMeasure; infer_instance
  have h := part2 (graphMeasure A a b) 2 ?_ ε hε
  · have hu : (graphMeasure A a b).real Set.univ = b - a := by
      unfold graphMeasure
      rw [map_measureReal_apply hm MeasurableSet.univ]
      simp [hab]
    rw [hu] at h
    linarith
  · intro z r hr
    unfold graphMeasure
    rw [map_measureReal_apply hm Metric.isClosed_closedBall.measurableSet]
    calc _ ≤ (volume.restrict (Set.Icc a b)).real (Metric.closedBall z.re r) := by
          apply measureReal_mono
          · intro x hx
            simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hx ⊢
            have := Complex.abs_re_le_norm ((x : ℂ) + (A x : ℂ) * Complex.I - z)
            simp at this
            exact this.trans hx
          · exact measure_ne_top _ _
      _ ≤ volume.real (Metric.closedBall z.re r) := by
          apply ENNReal.toReal_mono
          · exact measure_closedBall_lt_top.ne
          · exact Measure.restrict_apply_le _ _
      _ = 2 * r := by
          rw [Measure.real, Real.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_432115.main := by
  refine ⟨OMA_Helpers.melnikov, ?_, ?_⟩
  · intro μ _ C hC ε hε
    exact OMA_Helpers.part2 μ C hC ε hε
  · intro A K hA a b hab ε hε
    exact OMA_Helpers.part3 A K hA a b hab ε hε
