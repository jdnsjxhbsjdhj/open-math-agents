import OMAStatements.S_arxiv_2202_13584

namespace OMA.P_arxiv_2202_13584

open OMA.S_arxiv_2202_13584
open MeasureTheory
open scoped ENNReal NNReal

variable {n : ℕ} {a p q : ℝ}

/-- Testing the inequality on an indicator function. -/
lemma test (hp : 0 < p) (hq : 0 < q) {C : ℝ≥0}
    (hC : ∀ f : ST n → ℝ≥0∞, Measurable f → (∫⁻ z, conv a f z ^ q) ^ (1 / q) ≤ C * (∫⁻ z, f z ^ p) ^ (1 / p))
    {S T : Set (ST n)} (hS : MeasurableSet S) (hT : MeasurableSet T) {L : ℝ≥0∞} (h : ∀ z ∈ T, L ≤ ∫⁻ w in S, K a (z - w)) :
    L * volume T ^ (1 / q) ≤ C * volume S ^ (1 / p) := by
  have h1 := hC (S.indicator 1) (measurable_one.indicator hS)
  have h2 : ∫⁻ z, (S.indicator 1 z : ℝ≥0∞) ^ p = volume S := by
    rw [← lintegral_indicator_one hS]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ S
    · simp [hz]
    · simp [hz, hp]
  have h3 : ∀ z, conv a (S.indicator 1) z = ∫⁻ w in S, K a (z - w) := by
    intro z
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ S
    · simp [hw]
    · simp [hw]
  rw [h2] at h1
  refine le_trans ?_ h1
  have h4 : L ^ q * volume T ≤ ∫⁻ z, conv a (S.indicator 1) z ^ q := by
    rw [← setLIntegral_const]
    refine le_trans (setLIntegral_mono' hT fun z hz => ?_) (setLIntegral_le_lintegral T _)
    rw [h3]
    exact ENNReal.rpow_le_rpow (h z hz) hq.le
  have h5 := ENNReal.rpow_le_rpow h4 (one_div_nonneg.2 hq.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hq.le), ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one] at h5

/-- Comparison of powers for small d. -/
lemma expo {K1 K2 e1 e2 : ℝ} (hK : 0 < K1) (h : ∀ d : ℝ, 0 < d → d ≤ 1 → K1 * d ^ e1 ≤ K2 * d ^ e2) : e2 ≤ e1 := by
  by_contra hlt
  push Not at hlt
  have hg : 0 < e2 - e1 := sub_pos.2 hlt
  have h1 := h 1 one_pos le_rfl
  simp only [Real.one_rpow, mul_one] at h1
  have hK2 : 0 < K2 := lt_of_lt_of_le hK h1
  obtain ⟨M, hM⟩ : ∃ M, M = K2 / K1 + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; have := div_pos hK2 hK; linarith
  have hM0 : 0 < M := by linarith
  have hd : 0 < M ^ (-(1 / (e2 - e1))) := Real.rpow_pos_of_pos hM0 _
  have h2 := h _ hd (Real.rpow_le_one_of_one_le_of_nonpos hM1 (by have := one_div_pos.2 hg; linarith))
  rw [← Real.rpow_mul hM0.le, ← Real.rpow_mul hM0.le] at h2
  have e : -(1 / (e2 - e1)) * e1 = 1 + -(1 / (e2 - e1)) * e2 := by field_simp; ring
  rw [e, Real.rpow_add hM0, Real.rpow_one] at h2
  have h3 : 0 < M ^ (-(1 / (e2 - e1)) * e2) := Real.rpow_pos_of_pos hM0 _
  have h4 : K1 * M ≤ K2 := by
    refine le_of_mul_le_mul_right ?_ h3
    linarith
  rw [hM, mul_add, mul_div_cancel₀ _ hK.ne'] at h4
  linarith

lemma pw {d V r s : ℝ} (hd : 0 < d) (hV : 0 < V) : (d ^ r * V) ^ s = d ^ (r * s) * V ^ s := by
  rw [Real.mul_rpow (Real.rpow_nonneg hd.le _) hV.le, Real.rpow_mul hd.le]

/-- The inequality between exponents obtained from sets of known measure. -/
lemma realize (hp : 0 < p) (hq : 0 < q) {C : ℝ≥0}
    (hC : ∀ f : ST n → ℝ≥0∞, Measurable f → (∫⁻ z, conv a f z ^ q) ^ (1 / q) ≤ C * (∫⁻ z, f z ^ p) ^ (1 / p)) (ha : 0 < a)
    {S T : Set (ST n)} (hS : MeasurableSet S) (hT : MeasurableSet T) {d r1 r2 r3 V1 V2 R : ℝ} (hd : 0 < d) (hV1 : 0 < V1) (hV2 : 0 < V2)
    (hR : 0 < R) (h1 : volume S = ENNReal.ofReal (d ^ r1 * V1)) (h2 : volume T = ENNReal.ofReal (d ^ r2 * V2))
    (h3 : ∀ z ∈ T, ∀ w ∈ S, |‖(z - w).1‖ ^ 2 - (z - w).2 ^ 2| ≤ d ^ r3 * R) :
    (R ^ (-a) * V1 * V2 ^ (1 / q)) * d ^ (r3 * (-a) + r1 + r2 * (1 / q)) ≤ (C * V1 ^ (1 / p)) * d ^ (r1 * (1 / p)) := by
  have p1 : 0 < d ^ r1 * V1 := mul_pos (Real.rpow_pos_of_pos hd _) hV1
  have p2 : 0 < d ^ r2 * V2 := mul_pos (Real.rpow_pos_of_pos hd _) hV2
  have p3 : 0 < d ^ r3 * R := mul_pos (Real.rpow_pos_of_pos hd _) hR
  have h4 := test hp hq hC hS hT (L := ENNReal.ofReal (d ^ r3 * R) ^ (-a) * volume S) (fun z hz => by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hS fun w hw => ?_
    unfold K
    rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (h3 z hz w hw)) ha.le))
  rw [h1, h2, ENNReal.ofReal_rpow_of_pos p3, ENNReal.ofReal_rpow_of_pos p2, ENNReal.ofReal_rpow_of_pos p1,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg p3.le _), ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg p3.le _) p1.le),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg C),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C) (Real.rpow_nonneg p1.le _))] at h4
  rw [pw hd hR, pw hd hV2, pw hd hV1] at h4
  rw [Real.rpow_add hd, Real.rpow_add hd]
  calc _ = d ^ (r3 * -a) * R ^ (-a) * (d ^ r1 * V1) * (d ^ (r2 * (1 / q)) * V2 ^ (1 / q)) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

/-! ### The sets -/

/-- A cylinder of size d. -/
def cyl (n : ℕ) (d : ℝ) : Set (ST n) := Metric.ball 0 d ×ˢ Set.Ioo (-d) d

/-- A neighbourhood of a part of the cone. -/
def tube (n : ℕ) (d : ℝ) : Set (ST n) := {z | (1 < ‖z.1‖ ∧ ‖z.1‖ < 2) ∧ (‖z.1‖ - d < z.2 ∧ z.2 < ‖z.1‖ + d)}

lemma cyl_meas (d : ℝ) : MeasurableSet (cyl n d) := measurableSet_ball.prod measurableSet_Ioo

lemma tube_meas (d : ℝ) : MeasurableSet (tube n d) := by
  have h1 : Measurable fun z : ST n => ‖z.1‖ := measurable_fst.norm
  have h2 : Measurable fun z : ST n => z.2 := measurable_snd
  exact ((measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 measurable_const)).inter
    ((measurableSet_lt (h1.sub_const d) h2).inter (measurableSet_lt h2 (h1.add_const d)))

lemma cyl_vol (n : ℕ) : ∃ V : ℝ, 0 < V ∧ ∀ d : ℝ, 0 < d → volume (cyl n d) = ENNReal.ofReal (d ^ ((n : ℝ) + 1) * V) := by
  have h1 : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := Metric.measure_ball_pos _ _ one_pos
  have h2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨(volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * 2, by have := ENNReal.toReal_pos h1.ne' h2; linarith, ?_⟩
  intro d hd
  have e1 : volume (cyl n d) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) d) * volume (Set.Ioo (-d) d) :=
    Measure.prod_prod _ _
  rw [e1, Measure.addHaar_ball_of_pos _ _ hd, finrank_euclideanSpace_fin, Real.volume_Ioo, ← ENNReal.ofReal_toReal h2,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  rw [Real.rpow_add hd, Real.rpow_natCast, Real.rpow_one]
  ring

lemma tube_vol (hn : 1 ≤ n) : ∃ V : ℝ, 0 < V ∧ ∀ d : ℝ, 0 < d → volume (tube n d) = ENNReal.ofReal (d ^ (1 : ℝ) * V) := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := {x | 1 < ‖x‖ ∧ ‖x‖ < 2}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hne : A.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ (3 / 2), ?_⟩
    change 1 < ‖_‖ ∧ ‖_‖ < 2
    rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    constructor <;> norm_num
  have h1 : 0 < volume A := hA.measure_pos _ hne
  have h2 : volume A ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 2)).ne (measure_mono fun x hx => ?_)
    rw [mem_ball_zero_iff]
    exact hx.2
  refine ⟨(volume A).toReal * 2, by have := ENNReal.toReal_pos h1.ne' h2; linarith, ?_⟩
  intro d hd
  have e1 : volume (tube n d) = ∫⁻ x, volume (Prod.mk x ⁻¹' tube n d) := Measure.prod_apply (tube_meas d)
  have e2 : ∀ x, volume (Prod.mk x ⁻¹' tube n d) = A.indicator (fun _ => ENNReal.ofReal (2 * d)) x := by
    intro x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' tube n d = Set.Ioo (‖x‖ - d) (‖x‖ + d) := by
        ext t
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [this, Real.volume_Ioo]
      congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' tube n d = ∅ := by
        ext t
        exact ⟨fun h => hx h.1, fun h => h.elim⟩
      rw [this, measure_empty]
  simp only [e2] at e1
  rw [e1, lintegral_indicator_const hA.measurableSet, ← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, Real.rpow_one]
  congr 1; ring

lemma ker_cyl {d : ℝ} {z w : ST n} (hz : z ∈ cyl n d) (hw : w ∈ cyl n d) :
    |‖(z - w).1‖ ^ 2 - (z - w).2 ^ 2| ≤ d ^ (2 : ℝ) * 4 := by
  obtain ⟨z1, z2, z3⟩ := hz
  obtain ⟨w1, w2, w3⟩ := hw
  rw [mem_ball_zero_iff] at z1 w1
  have h1 : ‖(z - w).1‖ ≤ 2 * d := by
    have := norm_sub_le z.1 w.1
    rw [Prod.fst_sub]; linarith
  have h2 : |(z - w).2| ≤ 2 * d := by
    rw [Prod.snd_sub, abs_le]; constructor <;> linarith
  have h3 : (z - w).2 ^ 2 ≤ (2 * d) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : ‖(z - w).1‖ ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [Real.rpow_two, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖(z - w).1‖, sq_nonneg (z - w).2]

lemma ker_tube {d : ℝ} (hd1 : d ≤ 1) {z w : ST n} (hz : z ∈ tube n d) (hw : w ∈ cyl n d) :
    |‖(z - w).1‖ ^ 2 - (z - w).2 ^ 2| ≤ d ^ (1 : ℝ) * 21 := by
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := hz
  obtain ⟨w1, w2, w3⟩ := hw
  rw [mem_ball_zero_iff] at w1
  have hd : 0 < d := by linarith
  have h1 : |‖(z - w).1‖ - ‖z.1‖| ≤ d := by
    have := abs_norm_sub_norm_le (z - w).1 z.1
    rw [Prod.fst_sub, sub_sub_cancel_left, norm_neg] at this
    rw [Prod.fst_sub]; linarith
  have h2 : 0 ≤ (z - w).2 + d := by rw [Prod.snd_sub]; linarith
  have h2' : |(z - w).2 - ‖z.1‖| ≤ 2 * d := by rw [Prod.snd_sub, abs_le]; constructor <;> linarith
  rw [abs_le] at h1 h2'
  have h5 : |‖(z - w).1‖ - (z - w).2| ≤ 3 * d := by rw [abs_le]; constructor <;> linarith
  have h6 : |‖(z - w).1‖ + (z - w).2| ≤ 7 := by
    have := norm_nonneg (z - w).1
    rw [abs_le]; constructor <;> linarith
  rw [Real.rpow_one, show ‖(z - w).1‖ ^ 2 - (z - w).2 ^ 2 = (‖(z - w).1‖ - (z - w).2) * (‖(z - w).1‖ + (z - w).2) by ring, abs_mul]
  calc _ ≤ (3 * d) * 7 := mul_le_mul h5 h6 (abs_nonneg _) (by linarith)
    _ = d * 21 := by ring

lemma ker_symm (z w : ST n) : |‖(z - w).1‖ ^ 2 - (z - w).2 ^ 2| = |‖(w - z).1‖ ^ 2 - (w - z).2 ^ 2| := by
  rw [← neg_sub w z, Prod.fst_neg, Prod.snd_neg, norm_neg, neg_sq]

/-! ### Local integrability -/

lemma div_one (r : ℝ) : ∫⁻ s in Set.Ioo r (r + 1 / 3), ENNReal.ofReal (3 * (s - r)) ^ (-1 : ℝ) = ∞ := by
  by_contra h
  have e : ∀ s ∈ Set.Ioo r (r + 1 / 3), ENNReal.ofReal (3 * (s - r)) ^ (-1 : ℝ) = ENNReal.ofReal ((3 * (s - r))⁻¹) := by
    intro s hs
    rw [ENNReal.ofReal_rpow_of_pos (by linarith [hs.1]), Real.rpow_neg_one]
  rw [setLIntegral_congr_fun measurableSet_Ioo e] at h
  have h1 : IntegrableOn (fun s : ℝ => (3 * (s - r))⁻¹) (Set.Ioo r (r + 1 / 3)) := by
    refine (lintegral_ofReal_ne_top_iff_integrable ?_ ?_).1 h
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have : 0 < 3 * (s - r) := by linarith [hs.1]
      exact (inv_pos.2 this).le
  have h2 : IntegrableOn (fun s : ℝ => (s - r)⁻¹) (Set.Ioo r (r + 1 / 3)) := by
    refine (h1.const_mul 3).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [mul_inv]
    ring
  have h3 : IntervalIntegrable (fun s : ℝ => (s - r)⁻¹) volume r (r + 1 / 3) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
    exact h2
  rw [intervalIntegrable_sub_inv_iff] at h3
  rcases h3 with h3 | h3
  · linarith
  · exact h3 Set.left_mem_uIcc

lemma inner_top (ha : 1 ≤ a) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∫⁻ s in Set.Ioo 0 2, ENNReal.ofReal |r ^ 2 - s ^ 2| ^ (-a) = ∞ := by
  rw [eq_top_iff, ← div_one r]
  refine le_trans (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
    (lintegral_mono_set (Set.Ioo_subset_Ioo h0 (by linarith)))
  obtain ⟨h2, h3⟩ := hs
  have h4 : |r ^ 2 - s ^ 2| ≤ 3 * (s - r) := by
    rw [abs_le]; constructor <;> nlinarith
  have h5 : ENNReal.ofReal (3 * (s - r)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  refine (ENNReal.rpow_le_rpow_of_exponent_ge h5 (neg_le_neg ha)).trans ?_
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h4) (by linarith))

lemma K_meas (a : ℝ) : Measurable (K (n := n) a) := by
  unfold K
  fun_prop

lemma local_top (ha : 1 ≤ a) {z : ST n} (hz : z ∈ cyl n 1) : ∫⁻ w in cyl n 4, K a (z - w) = ∞ := by
  rw [← lintegral_indicator (cyl_meas 4)]
  have i1 : (volume : Measure (ST n)).IsAddHaarMeasure :=
    (inferInstance : ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume : Measure ℝ)).IsAddHaarMeasure)
  have h1 := lintegral_sub_left_eq_self (μ := (volume : Measure (ST n))) (fun w => (cyl n 4).indicator (fun w => K a (z - w)) w) z
  rw [← h1, eq_top_iff]
  have h2 : ∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ Set.Ioo (0 : ℝ) 2, K a u = ∞ := by
    have e1 : ∫⁻ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ Set.Ioo (0 : ℝ) 2, K a u
        = ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 2, K a (x, s) := by
      have : (volume : Measure (ST n)) = (volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume := rfl
      rw [this, ← Measure.prod_restrict, lintegral_prod _ (K_meas a).aemeasurable]
    rw [e1]
    have e2 : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∫⁻ s in Set.Ioo (0 : ℝ) 2, K a (x, s) = ∞ := by
      intro x hx
      rw [mem_ball_zero_iff] at hx
      exact inner_top ha (norm_nonneg x) hx
    rw [setLIntegral_congr_fun measurableSet_ball e2, setLIntegral_const, ENNReal.top_mul]
    exact (Metric.measure_ball_pos _ _ one_pos).ne'
  rw [← h2, ← lintegral_indicator (measurableSet_ball.prod measurableSet_Ioo)]
  refine lintegral_mono fun u => ?_
  by_cases hu : u ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ Set.Ioo (0 : ℝ) 2
  · have h3 : z - u ∈ cyl n 4 := by
      obtain ⟨u1, u2, u3⟩ := hu
      obtain ⟨z1, z2, z3⟩ := hz
      rw [mem_ball_zero_iff] at u1 z1
      refine ⟨?_, ?_, ?_⟩
      · rw [mem_ball_zero_iff, Prod.fst_sub]
        have := norm_sub_le z.1 u.1
        linarith
      · rw [Prod.snd_sub]; linarith
      · rw [Prod.snd_sub]; linarith
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem h3, sub_sub_cancel]
  · rw [Set.indicator_of_notMem hu]
    exact bot_le

end OMA.P_arxiv_2202_13584

open OMA.P_arxiv_2202_13584 OMA.S_arxiv_2202_13584 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_13584.main := by
  intro n a p q hn ha hp1 hq ⟨C, hC⟩
  have hp : 0 < p := by linarith
  obtain ⟨V, hV, hcyl⟩ := cyl_vol n
  obtain ⟨W, hW, htube⟩ := tube_vol hn
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have cond1 : ∀ d : ℝ, 0 < d → ((4 : ℝ) ^ (-a) * V * V ^ (1 / q)) * d ^ (2 * (-a) + ((n : ℝ) + 1) + ((n : ℝ) + 1) * (1 / q))
      ≤ (C * V ^ (1 / p)) * d ^ (((n : ℝ) + 1) * (1 / p)) := fun d hd =>
    realize hp hq hC ha (cyl_meas d) (cyl_meas d) hd hV hV (by norm_num) (hcyl d hd) (hcyl d hd) fun z hz w hw => ker_cyl hz hw
  have k1 : 0 < (4 : ℝ) ^ (-a) * V * V ^ (1 / q) := by positivity
  have s1 := expo k1 fun d hd _ => cond1 d hd
  have s2 := expo (e1 := -(2 * (-a) + ((n : ℝ) + 1) + ((n : ℝ) + 1) * (1 / q))) (e2 := -(((n : ℝ) + 1) * (1 / p))) k1
    (fun d hd _ => by
      have := cond1 d⁻¹ (inv_pos.2 hd)
      rwa [Real.inv_rpow hd.le, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le, ← Real.rpow_neg hd.le] at this)
  have s3 := expo (by positivity) fun d hd hd1 =>
    realize hp hq hC ha (cyl_meas d) (tube_meas d) (r3 := 1) (R := 21) hd hV hW (by norm_num) (hcyl d hd) (htube d hd)
      fun z hz w hw => ker_tube hd1 hz hw
  have s4 := expo (by positivity) fun d hd hd1 =>
    realize hp hq hC ha (tube_meas d) (cyl_meas d) (r3 := 1) (R := 21) hd hW hV (by norm_num) (htube d hd) (hcyl d hd)
      fun z hz w hw => by rw [ker_symm]; exact ker_tube hd1 hw hz
  have hscale : 2 * a = ((n : ℝ) + 1) * (1 - 1 / p + 1 / q) := by linarith
  have hlt : a < 1 := by
    by_contra h
    push Not at h
    have h1 := test hp hq hC (cyl_meas 4) (cyl_meas 1) (L := ⊤) fun z hz => (local_top h hz).ge
    rw [hcyl 1 one_pos, hcyl 4 (by norm_num), ENNReal.top_mul, top_le_iff] at h1
    · exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) h1
    · refine (ENNReal.rpow_pos ?_ ENNReal.ofReal_ne_top).ne'
      rw [ENNReal.ofReal_pos]; positivity
  refine ⟨hscale, hlt, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hn0]
    nlinarith
  · rw [div_eq_mul_one_div]; linarith
  · rw [div_eq_mul_one_div ((n : ℝ) + 1) q]; linarith
