import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Dense regime of the Wolff range: a hairbrush argument.
-- At each point we choose the finest scale A ^ (-j) at which a cap still carries a fixed share of
-- the tubes through the point. Inside such a cap the tubes are spread at relative scale 1 / A, and
-- the hairbrush of a typical tube fills the claimed volume. No induction on scales is needed.
-- Tube lemmas adapted from the accepted proof of the sibling step H1.

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube)

/-- Ambient space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem vol_ball_le (x : E3) {r : ℝ} (hr : 0 ≤ r) : volume (ball x r) ≤ ENNReal.ofReal (5 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 ≤ r ^ 3 := by positivity
  nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left Real.pi_lt_d2.le h3]

/-- Volume of a piece of a tube with parameters in an interval of length `L`. -/
theorem piece (a v : E3) (hv : ‖v‖ = 1) {δ L t0 : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (S : Set E3)
    (hS : ∀ x ∈ S, ∃ t : ℝ, t0 ≤ t ∧ t ≤ t0 + L ∧ ‖x - (a + t • v)‖ < δ) :
    volume S ≤ ENNReal.ofReal (40 * δ ^ 2 * (L + δ)) := by
  have hcov : S ⊆ ⋃ k ∈ Finset.range (⌊L / δ⌋₊ + 1), ball (a + (t0 + k * δ) • v) (2 * δ) := by
    intro x hx
    obtain ⟨t, h0, h1, h⟩ := hS x hx
    have hq : 0 ≤ (t - t0) / δ := div_nonneg (by linarith) hδ.le
    refine Set.mem_iUnion₂.mpr ⟨⌊(t - t0) / δ⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have f1 := Nat.floor_le hq
      have f2 := Nat.lt_floor_add_one ((t - t0) / δ)
      set k : ℝ := (⌊(t - t0) / δ⌋₊ : ℝ)
      rw [le_div_iff₀ hδ] at f1
      rw [div_lt_iff₀ hδ] at f2
      rw [mem_ball, dist_eq_norm]
      have e : x - (a + (t0 + k * δ) • v) = (x - (a + t • v)) + (t - t0 - k * δ) • v := by
        module
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
  calc volume S ≤ volume (⋃ k ∈ Finset.range (⌊L / δ⌋₊ + 1), ball (a + (t0 + k * δ) • v) (2 * δ)) :=
        measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range (⌊L / δ⌋₊ + 1), volume (ball (a + (t0 + k * δ) • v) (2 * δ)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range (⌊L / δ⌋₊ + 1), ENNReal.ofReal (5 * (2 * δ) ^ 3) :=
        Finset.sum_le_sum fun k _ => vol_ball_le _ (by positivity)
    _ = ENNReal.ofReal ((⌊L / δ⌋₊ + 1 : ℕ) * (5 * (2 * δ) ^ 3)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have f1 := Nat.floor_le (div_nonneg hL hδ.le)
        rw [le_div_iff₀ hδ] at f1
        push_cast
        have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left f1 hd2]

theorem tube_vol (a v : E3) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    volume (thickening δ (affineSegment ℝ a (a + v))) ≤ ENNReal.ofReal (80 * δ ^ 2) := by
  refine (piece a v hv (L := 1) (t0 := 0) hδ zero_le_one _ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, h0, h1, h⟩ := mem_tube.mp hx
    exact ⟨t, h0, by linarith, h⟩
  · have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hd2]

/-- Transversality of two unit vectors at small distance. -/
theorem transv (v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1) (p q : ℝ) :
    |p| * ‖v - w‖ ≤ 2 * ‖p • v - q • w‖ := by
  have e1 := norm_sub_sq_real v w
  have e2 := norm_sub_sq_real (p • v) (q • w)
  rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, hv, hw, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at e2
  rw [hv, hw] at e1
  set c := inner ℝ v w
  have hd2 : ‖v - w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hd
  have hc0 : 0 ≤ c := by nlinarith
  have hc1 : 0 ≤ 1 - c := by nlinarith [sq_nonneg ‖v - w‖]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, sq_abs, e1, e2]
  have h1 : 0 ≤ p ^ 2 * ((1 - c) * (1 + 2 * c)) := by positivity
  nlinarith [sq_nonneg (q - p * c)]

theorem inter_vol (a b v w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1)
    (hne : v ≠ w) {δ : ℝ} (hδ : 0 < δ) :
    volume (thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w)))
      ≤ ENNReal.ofReal (680 * δ ^ 3 * (1 / ‖v - w‖)) := by
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set S := thickening δ (affineSegment ℝ a (a + v)) ∩ thickening δ (affineSegment ℝ b (b + w))
    with hSdef
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h, measure_empty]; exact zero_le
  obtain ⟨t0, _, _, ht0⟩ := mem_tube.mp hx0.1
  obtain ⟨s0, _, _, hs0⟩ := mem_tube.mp hx0.2
  have hone : 1 ≤ 1 / ‖v - w‖ := (one_le_div hpos).mpr hd
  refine (piece a v hv (L := 16 * δ / ‖v - w‖) (t0 := t0 - 8 * δ / ‖v - w‖) hδ (by positivity)
    S ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, _, _, ht⟩ := mem_tube.mp hx.1
    obtain ⟨s, _, _, hs⟩ := mem_tube.mp hx.2
    have e : (t - t0) • v - (s - s0) • w =
        ((x0 - (a + t0 • v)) - (x - (a + t • v))) + ((x - (b + s • w)) - (x0 - (b + s0 • w))) := by
      module
    have hn : ‖(t - t0) • v - (s - s0) • w‖ ≤ 4 * δ := by
      rw [e]
      have n1 := norm_add_le ((x0 - (a + t0 • v)) - (x - (a + t • v)))
        ((x - (b + s • w)) - (x0 - (b + s0 • w)))
      have n2 := norm_sub_le (x0 - (a + t0 • v)) (x - (a + t • v))
      have n3 := norm_sub_le (x - (b + s • w)) (x0 - (b + s0 • w))
      linarith
    have hT := transv v w hv hw hd (t - t0) (s - s0)
    have hab : |t - t0| ≤ 8 * δ / ‖v - w‖ := by
      rw [le_div_iff₀ hpos]; linarith
    rw [abs_le] at hab
    refine ⟨t, by linarith [hab.1], ?_, ht⟩
    have : 16 * δ / ‖v - w‖ = 8 * δ / ‖v - w‖ + 8 * δ / ‖v - w‖ := by ring
    rw [this]
    linarith [hab.2]
  · have e : 40 * δ ^ 2 * (16 * δ / ‖v - w‖ + δ) = 640 * δ ^ 3 * (1 / ‖v - w‖) + 40 * δ ^ 3 := by
      ring
    rw [e]
    have h3 : 0 ≤ 40 * δ ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hone h3]

/-- Planar packing bound. -/
theorem packing {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (hF : finrank ℝ F = 2) {ι : Type*} (s : Finset ι)
    (f : ι → F) (x : F) {r ρ : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * ρ ≤ ‖f i - f j‖)
    (hball : ∀ i ∈ s, ‖f i - x‖ ≤ r) : (s.card : ℝ) * ρ ^ 2 ≤ (r + ρ) ^ 2 := by
  have hdisj : Set.PairwiseDisjoint (↑s) fun i => ball (f i) ρ := by
    intro i hi j hj hij
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    linarith [hsep i hi j hj hij]
  have hsub : (⋃ i ∈ s, ball (f i) ρ) ⊆ ball x (r + ρ) := by
    refine Set.iUnion₂_subset fun i hi => ball_subset_ball' ?_
    rw [dist_eq_norm]
    linarith [hball i hi]
  have h := measure_mono (μ := (volume : Measure F)) hsub
  rw [measure_biUnion_finset hdisj (fun i _ => measurableSet_ball)] at h
  simp only [Measure.addHaar_ball_of_pos volume _ hρ,
    Measure.addHaar_ball_of_pos volume _ (add_pos_of_nonneg_of_pos hr hρ), hF] at h
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at h
  have h0 : (volume : Measure F) (ball 0 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have h1 : (volume : Measure F) (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left h0 h1).mp h
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-- Projection along the cap centre nearly preserves differences of unit vectors in the cap. -/
theorem proj_lower (u v w : E3) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvu : ‖v - u‖ ≤ 1 / 10) (hwu : ‖w - u‖ ≤ 1 / 10) :
    ‖v - w‖ / 2 ≤ ‖((ℝ ∙ u)ᗮ).orthogonalProjectionOnto (v - w)‖ := by
  have hpy := Submodule.norm_sq_eq_add_norm_sq_projection (𝕜 := ℝ) (v - w) (ℝ ∙ u)
  have hs : ‖(ℝ ∙ u).orthogonalProjectionOnto (v - w)‖ = |inner ℝ u (v - w)| := by
    have := Submodule.starProjection_unit_singleton ℝ hu (v - w)
    have h0 : ‖(ℝ ∙ u).orthogonalProjectionOnto (v - w)‖ = ‖(ℝ ∙ u).starProjection (v - w)‖ := rfl
    rw [h0, this, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have hz : inner ℝ (v + w) (v - w) = 0 := by
    rw [real_inner_add_sub_eq_zero_iff, hv, hw]
  have hin : inner ℝ u (v - w) = -(1 / 2) * inner ℝ ((v - u) + (w - u)) (v - w) := by
    have : (v - u) + (w - u) = (v + w) - (2 : ℝ) • u := by module
    rw [this, inner_sub_left, hz, real_inner_smul_left]
    ring
  have hb : |inner ℝ u (v - w)| ≤ 1 / 10 * ‖v - w‖ := by
    rw [hin, abs_mul]
    have h1 := abs_real_inner_le_norm ((v - u) + (w - u)) (v - w)
    have h2 := norm_add_le (v - u) (w - u)
    have h3 : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
    rw [h3]
    nlinarith [norm_nonneg (v - w),
      mul_le_mul_of_nonneg_right (h2.trans (add_le_add hvu hwu)) (norm_nonneg (v - w))]
  rw [hs] at hpy
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hb2 : |inner ℝ u (v - w)| ^ 2 ≤ (1 / 10 * ‖v - w‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith [sq_nonneg ‖v - w‖]

theorem count (u : E3) (V : Finset E3) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (hs : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) (v : E3) (r : ℝ) (hr : δ ≤ r) :
    ((V.filter fun w => ‖v - w‖ < r).card : ℝ) ≤ 25 * (r / δ) ^ 2 := by
  haveI : Fact (finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hF : finrank ℝ (ℝ ∙ u)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hu0
  have hp := packing hF (V.filter fun w => ‖v - w‖ < r)
    (fun w => ((ℝ ∙ u)ᗮ).orthogonalProjectionOnto w) (((ℝ ∙ u)ᗮ).orthogonalProjectionOnto v)
    (ρ := δ / 4) (r := r) (by positivity) (hδ.le.trans hr)
    (by
      intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).1
      have hj' := (Finset.mem_filter.mp hj).1
      have := proj_lower u i j hu (hV i hi').1 (hV j hj').1
        (by simpa [dist_eq_norm] using (hV i hi').2) (by simpa [dist_eq_norm] using (hV j hj').2)
      rw [← map_sub]
      linarith [hs i hi' j hj' hij])
    (by
      intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      rw [← map_sub]
      refine (Submodule.norm_orthogonalProjectionOnto_apply_le _ _).trans ?_
      rw [norm_sub_rev]
      exact hi'.le)
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  have : (r + δ / 4) ^ 2 ≤ (5 / 4 * r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith

/-- The L2 inequality with a free parameter. -/
theorem l2 {ι : Type*} (V : Finset ι) (Y : ι → Set E3) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (l : ℝ) :
    2 * l * ∑ v ∈ V, volume.real (Y v) ≤
      ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) + l ^ 2 * volume.real (⋃ v ∈ V, Y v) := by
  classical
  have hUm : MeasurableSet (⋃ v ∈ V, Y v) := Finset.measurableSet_biUnion V hm
  have hUf : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
    ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne
  have hint : ∀ s : Set E3, MeasurableSet s → volume s ≠ ⊤ →
      Integrable (s.indicator (1 : E3 → ℝ)) volume := fun s hs hs' =>
    (integrable_indicator_iff hs).mpr (integrableOn_const hs')
  have hI : ∀ v ∈ V, Integrable ((Y v).indicator (1 : E3 → ℝ)) volume := fun v hv =>
    hint _ (hm v hv) (hf v hv)
  have hII : ∀ v ∈ V, ∀ w ∈ V, Integrable ((Y v ∩ Y w).indicator (1 : E3 → ℝ)) volume :=
    fun v hv w hw => hint _ ((hm v hv).inter (hm w hw))
      (measure_ne_top_of_subset Set.inter_subset_left (hf v hv))
  have hUI := hint _ hUm hUf
  have key : ∫ x, 2 * l * ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x ≤
      ∫ x, (∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x +
        l ^ 2 * (⋃ v ∈ V, Y v).indicator (1 : E3 → ℝ) x) := by
    refine integral_mono ((integrable_finset_sum V hI).const_mul _)
      ((integrable_finset_sum V fun v hv => integrable_finset_sum V (hII v hv)).add
        (hUI.const_mul _)) fun x => ?_
    have hsq : ∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x =
        (∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [Set.inter_indicator_one]
      rfl
    show 2 * l * ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x ≤
      ∑ v ∈ V, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x +
        l ^ 2 * (⋃ v ∈ V, Y v).indicator (1 : E3 → ℝ) x
    rw [hsq]
    by_cases hx : x ∈ ⋃ v ∈ V, Y v
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      nlinarith [sq_nonneg (∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x - l)]
    · have h0 : ∑ v ∈ V, (Y v).indicator (1 : E3 → ℝ) x = 0 := by
        refine Finset.sum_eq_zero fun v hv => Set.indicator_of_notMem (fun h => hx ?_) _
        exact Set.mem_iUnion₂.mpr ⟨v, hv, h⟩
      rw [h0, Set.indicator_of_notMem hx]
      simp
  rw [integral_const_mul, integral_finsetSum V hI,
    integral_add (integrable_finset_sum V fun v hv => integrable_finset_sum V (hII v hv))
      (hUI.const_mul _), integral_const_mul, integral_indicator_one hUm,
    integral_finsetSum V fun v hv => integrable_finset_sum V (hII v hv)] at key
  have e1 : ∑ v ∈ V, ∫ x, (Y v).indicator (1 : E3 → ℝ) x = ∑ v ∈ V, volume.real (Y v) :=
    Finset.sum_congr rfl fun v hv => integral_indicator_one (hm v hv)
  have e2 : ∑ v ∈ V, ∫ x, ∑ w ∈ V, (Y v ∩ Y w).indicator (1 : E3 → ℝ) x =
      ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [integral_finsetSum V (hII v hv)]
    exact Finset.sum_congr rfl fun w hw => integral_indicator_one ((hm v hv).inter (hm w hw))
  rw [e1, e2] at key
  exact key

/-- Choice of the parameter with a general row bound. -/
theorem arith2 {n U A B C Q D : ℝ} (hQ : 0 < Q) (hC : 0 < C) (hD : 0 < D)
    (hl2 : ∀ l : ℝ, 2 * l * A ≤ B + l ^ 2 * U) (hA : n * Q ≤ A) (hB : B ≤ C * n * D) :
    n * Q ^ 2 ≤ C * D * U := by
  have h := hl2 (C * D / Q)
  have h1 : 2 * (C * D / Q) * (n * Q) ≤ 2 * (C * D / Q) * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have e1 : 2 * (C * D / Q) * (n * Q) = 2 * (C * n * D) := by
    field_simp
  have h2 : C * n * D ≤ (C * D / Q) ^ 2 * U := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Q ^ 2 / (C * D) by positivity)
  have e2 : Q ^ 2 / (C * D) * (C * n * D) = n * Q ^ 2 := by
    field_simp
  have e3 : Q ^ 2 / (C * D) * ((C * D / Q) ^ 2 * U) = C * D * U := by
    field_simp
  rwa [e2, e3] at h3

/-- Dyadic summation of inverse distances under a linear count. -/
theorem dyadic_lin {ι : Type*} (s : Finset ι) (d : ι → ℝ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hd : ∀ i ∈ s, δ ≤ d i)
    (hc : ∀ r, δ ≤ r → ((s.filter fun i => d i < r).card : ℝ) ≤ C * (r / δ)) (J : ℕ) :
    ∑ i ∈ s, (if d i < 2 ^ J * δ then 1 / d i else 0) ≤ 2 * C * J / δ := by
  induction J with
  | zero =>
    rw [Finset.sum_eq_zero]
    · positivity
    · intro i hi
      rw [if_neg]
      have := hd i hi
      simpa using this
  | succ J ih =>
    have hR : 0 < 2 ^ J * δ := by positivity
    have h1 : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / d i else 0) ≤
        ∑ i ∈ s, ((if d i < 2 ^ J * δ then 1 / d i else 0) +
          (if d i < 2 ^ (J + 1) * δ then 1 / (2 ^ J * δ) else 0)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hdi : 0 < d i := hδ.trans_le (hd i hi)
      by_cases h2 : d i < 2 ^ (J + 1) * δ
      · rw [if_pos h2, if_pos h2]
        by_cases h3 : d i < 2 ^ J * δ
        · rw [if_pos h3]
          have : 0 ≤ 1 / (2 ^ J * δ) := by positivity
          linarith
        · rw [if_neg h3, zero_add]
          exact one_div_le_one_div_of_le hR (not_lt.mp h3)
      · rw [if_neg h2, if_neg h2, add_zero]
        split_ifs
        · positivity
        · exact le_rfl
    refine h1.trans ?_
    have h8 : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / (2 ^ J * δ) else 0) =
        ((s.filter fun i => d i < 2 ^ (J + 1) * δ).card : ℝ) * (1 / (2 ^ J * δ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_add_distrib, h8]
    have hge : δ ≤ 2 ^ (J + 1) * δ :=
      le_mul_of_one_le_left hδ.le (one_le_pow₀ one_le_two)
    have h4 := hc _ hge
    have h5 : ((s.filter fun i => d i < 2 ^ (J + 1) * δ).card : ℝ) * (1 / (2 ^ J * δ)) ≤
        C * (2 ^ (J + 1) * δ / δ) * (1 / (2 ^ J * δ)) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 : C * (2 ^ (J + 1) * δ / δ) * (1 / (2 ^ J * δ)) = 2 * C / δ := by
      rw [pow_succ]
      field_simp
    have h7 : 2 * C * ((J + 1 : ℕ) : ℝ) / δ = 2 * C * J / δ + 2 * C / δ := by
      push_cast; ring
    rw [h7]
    rw [h6] at h5
    exact add_le_add ih h5

theorem icc_card {R : ℝ} (hR : 4 ≤ R) : ((Finset.Icc ⌊-R⌋ ⌊R⌋).card : ℝ) ≤ 5 / 2 * R := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le R
  have h2 := Int.floor_le (-R)
  have h3 := Int.lt_floor_add_one R
  have h4 := Int.lt_floor_add_one (-R)
  have h0 : 0 ≤ ⌊R⌋ + 1 - ⌊-R⌋ := by
    have : (0 : ℝ) ≤ ((⌊R⌋ + 1 - ⌊-R⌋ : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have h5 : (((⌊R⌋ + 1 - ⌊-R⌋).toNat : ℕ) : ℝ) = ((⌊R⌋ + 1 - ⌊-R⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [h5]
  push_cast
  linarith

/-- Two coordinates determine a point of a small spherical cap, with a Lipschitz bound. -/
theorem sphere_coord {p p' q q' t t' δ : ℝ} (hδ : 0 < δ)
    (h : p ^ 2 + t ^ 2 + q ^ 2 = 1) (h' : p' ^ 2 + t' ^ 2 + q' ^ 2 = 1)
    (hp : 49 / 50 ≤ p) (hp' : 49 / 50 ≤ p') (hq : |q| ≤ 1 / 5) (hq' : |q'| ≤ 1 / 5)
    (ht : |t| ≤ 1 / 5) (ht' : |t'| ≤ 1 / 5) (h1 : |q - q'| < δ / 4) (h2 : |t - t'| < δ / 4) :
    (p - p') ^ 2 + (t - t') ^ 2 + (q - q') ^ 2 < δ ^ 2 := by
  have e : (p - p') * (p + p') = -((q - q') * (q + q')) - (t - t') * (t + t') := by
    linear_combination h - h'
  have a1 : |(q - q') * (q + q')| ≤ δ / 4 * (2 / 5) := by
    rw [abs_mul]
    refine mul_le_mul h1.le ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  have a2 : |(t - t') * (t + t')| ≤ δ / 4 * (2 / 5) := by
    rw [abs_mul]
    refine mul_le_mul h2.le ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  have a3 : |p - p'| * |p + p'| ≤ δ / 5 := by
    rw [← abs_mul, e]
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have a4 : 1 ≤ |p + p'| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have a5 : |p - p'| ≤ δ / 5 := by
    nlinarith [mul_le_mul_of_nonneg_left a4 (abs_nonneg (p - p'))]
  have b1 : (p - p') ^ 2 ≤ (δ / 5) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a5 2
  have b2 : (t - t') ^ 2 ≤ (δ / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2.le 2
  have b3 : (q - q') ^ 2 ≤ (δ / 4) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1.le 2
  nlinarith [sq_pos_of_pos hδ]

/-- Linear count of separated directions near a great circle. -/
theorem slab_count (w n : E3) (hw : ‖w‖ = 1) (hn : ‖n‖ = 1) (hwn : inner ℝ w n = 0)
    (H : Finset E3) {δ K : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K)
    (h1 : ∀ z ∈ H, ‖z‖ = 1) (h2 : ∀ z ∈ H, ‖w - z‖ ≤ 1 / 5)
    (h3 : ∀ z ∈ H, |inner ℝ n z| ≤ K * δ)
    (hs : ∀ v ∈ H, ∀ z ∈ H, v ≠ z → δ ≤ ‖v - z‖) (r : ℝ) (hr : δ ≤ r) :
    ((H.filter fun z => ‖w - z‖ < r).card : ℝ) ≤ 100 * K * (r / δ) := by
  classical
  have hnw : inner ℝ n w = 0 := by rw [real_inner_comm]; exact hwn
  have hon : Orthonormal ℝ (({0, 1} : Set (Fin 3)).restrict ![w, n, 0]) := by
    constructor
    · rintro ⟨i, hi⟩
      rcases hi with rfl | rfl
      · exact hw
      · exact hn
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact hwn
      · exact hnw
      · exact absurd rfl hij
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = w := by simpa using hb 0 (by simp)
  have hb1 : b 1 = n := by simpa using hb 1 (by simp)
  have hpy : ∀ z : E3, (inner ℝ w z) ^ 2 + (inner ℝ n z) ^ 2 + (inner ℝ (b 2) z) ^ 2 = ‖z‖ ^ 2 := by
    intro z
    have := b.sum_sq_norm_inner_right z
    rw [Fin.sum_univ_three, hb0, hb1] at this
    simpa only [Real.norm_eq_abs, sq_abs] using this
  have he1 : ‖b 2‖ = 1 := b.orthonormal.1 2
  have hew : inner ℝ (b 2) w = 0 := by
    rw [← hb0]; exact b.orthonormal.2 (by decide)
  have heb : ∀ z : E3, |inner ℝ (b 2) z| ≤ ‖w - z‖ := by
    intro z
    have h := abs_real_inner_le_norm (b 2) (w - z)
    rwa [inner_sub_right, hew, zero_sub, abs_neg, he1, one_mul] at h
  have hnb : ∀ z : E3, |inner ℝ n z| ≤ ‖w - z‖ := by
    intro z
    have h := abs_real_inner_le_norm n (w - z)
    rwa [inner_sub_right, hnw, zero_sub, abs_neg, hn, one_mul] at h
  have hwz : ∀ z ∈ H, 49 / 50 ≤ inner ℝ w z := by
    intro z hz
    have e := norm_sub_sq_real w z
    rw [hw, h1 z hz] at e
    have := pow_le_pow_left₀ (norm_nonneg _) (h2 z hz) 2
    linarith
  have hR1 : 4 ≤ 4 * (r / δ) := by
    have := (one_le_div hδ).mpr hr
    linarith
  have hR2 : 4 ≤ 4 * K := by linarith
  have hcard : (H.filter fun z => ‖w - z‖ < r).card ≤
      ((Finset.Icc ⌊-(4 * (r / δ))⌋ ⌊4 * (r / δ)⌋) ×ˢ (Finset.Icc ⌊-(4 * K)⌋ ⌊4 * K⌋)).card := by
    refine Finset.card_le_card_of_injOn
      (fun z => (⌊4 * (inner ℝ (b 2) z / δ)⌋, ⌊4 * (inner ℝ n z / δ)⌋)) ?_ ?_
    · intro z hz
      obtain ⟨hzH, hzr⟩ := Finset.mem_filter.mp hz
      have a1 : |inner ℝ (b 2) z / δ| ≤ r / δ := by
        rw [abs_div, abs_of_pos hδ]
        exact div_le_div_of_nonneg_right ((heb z).trans hzr.le) hδ.le
      have a2 : |inner ℝ n z / δ| ≤ K := by
        rw [abs_div, abs_of_pos hδ, div_le_iff₀ hδ]
        exact h3 z hzH
      rw [abs_le] at a1 a2
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
      exact ⟨⟨Int.floor_le_floor (by linarith [a1.1]), Int.floor_le_floor (by linarith [a1.2])⟩,
        ⟨Int.floor_le_floor (by linarith [a2.1]), Int.floor_le_floor (by linarith [a2.2])⟩⟩
    · intro z hz z' hz' hzz
      have hzH := (Finset.mem_filter.mp hz).1
      have hzH' := (Finset.mem_filter.mp hz').1
      simp only [Prod.mk.injEq] at hzz
      have c1 := Int.abs_sub_lt_one_of_floor_eq_floor hzz.1
      have c2 := Int.abs_sub_lt_one_of_floor_eq_floor hzz.2
      have d1 : |inner ℝ (b 2) z - inner ℝ (b 2) z'| < δ / 4 := by
        have e : 4 * (inner ℝ (b 2) z / δ) - 4 * (inner ℝ (b 2) z' / δ) =
          (inner ℝ (b 2) z - inner ℝ (b 2) z') * (4 / δ) := by ring
        rw [e, abs_mul, abs_of_pos (by positivity : 0 < 4 / δ), ← lt_div_iff₀ (by positivity)] at c1
        simpa using c1
      have d2 : |inner ℝ n z - inner ℝ n z'| < δ / 4 := by
        have e : 4 * (inner ℝ n z / δ) - 4 * (inner ℝ n z' / δ) =
          (inner ℝ n z - inner ℝ n z') * (4 / δ) := by ring
        rw [e, abs_mul, abs_of_pos (by positivity : 0 < 4 / δ), ← lt_div_iff₀ (by positivity)] at c2
        simpa using c2
      by_contra hne
      have hsep := hs z hzH z' hzH' hne
      have p1 := hpy z
      have p2 := hpy z'
      have p3 := hpy (z - z')
      rw [h1 z hzH, one_pow] at p1
      rw [h1 z' hzH', one_pow] at p2
      rw [inner_sub_right, inner_sub_right, inner_sub_right] at p3
      have := sphere_coord hδ p1 p2 (hwz z hzH) (hwz z' hzH') ((heb z).trans (h2 z hzH))
        ((heb z').trans (h2 z' hzH')) ((hnb z).trans (h2 z hzH)) ((hnb z').trans (h2 z' hzH')) d1 d2
      rw [p3] at this
      have := pow_le_pow_left₀ hδ.le hsep 2
      linarith
  have hc2 : ((H.filter fun z => ‖w - z‖ < r).card : ℝ) ≤
      ((Finset.Icc ⌊-(4 * (r / δ))⌋ ⌊4 * (r / δ)⌋).card : ℝ) *
        ((Finset.Icc ⌊-(4 * K)⌋ ⌊4 * K⌋).card : ℝ) := by
    rw [Finset.card_product] at hcard
    exact_mod_cast hcard
  refine hc2.trans ((mul_le_mul (icc_card hR1) (icc_card hR2) (Nat.cast_nonneg _)
    (by linarith)).trans (le_of_eq ?_))
  ring

/-- The part of a tube near a transversal line. -/
theorem near_vol (a v b w : E3) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖v - w‖ ≤ 1)
    {δ ρ α : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) (hα : 0 < α) (hαd : α ≤ ‖v - w‖) :
    volume (thickening δ (affineSegment ℝ b (b + w)) ∩ {x | ∃ t : ℝ, ‖x - (a + t • v)‖ < ρ})
      ≤ ENNReal.ofReal (680 * δ ^ 2 * (ρ / α)) := by
  set S := thickening δ (affineSegment ℝ b (b + w)) ∩ {x | ∃ t : ℝ, ‖x - (a + t • v)‖ < ρ}
    with hSdef
  have hρ0 : 0 < ρ := hδ.trans_le hρ
  rcases S.eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · rw [h, measure_empty]; exact zero_le
  obtain ⟨s0, _, _, hs0⟩ := mem_tube.mp hx0.1
  obtain ⟨t0, ht0⟩ := hx0.2
  refine (piece b w hw (L := 16 * (ρ / α)) (t0 := s0 - 8 * (ρ / α)) hδ (by positivity)
    S ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨s, _, _, hs⟩ := mem_tube.mp hx.1
    obtain ⟨t, ht⟩ := hx.2
    have e : (s - s0) • w - (t - t0) • v =
        ((x0 - (b + s0 • w)) - (x - (b + s • w))) + ((x - (a + t • v)) - (x0 - (a + t0 • v))) := by
      module
    have hn : ‖(s - s0) • w - (t - t0) • v‖ ≤ 4 * ρ := by
      rw [e]
      have n1 := norm_add_le ((x0 - (b + s0 • w)) - (x - (b + s • w)))
        ((x - (a + t • v)) - (x0 - (a + t0 • v)))
      have n2 := norm_sub_le (x0 - (b + s0 • w)) (x - (b + s • w))
      have n3 := norm_sub_le (x - (a + t • v)) (x0 - (a + t0 • v))
      linarith
    have hT := transv w v hw hv (by rw [norm_sub_rev]; exact hd) (s - s0) (t - t0)
    rw [norm_sub_rev w v] at hT
    have hab : |s - s0| ≤ 8 * (ρ / α) := by
      rw [mul_div_assoc', le_div_iff₀ hα]
      have := mul_le_mul_of_nonneg_left hαd (abs_nonneg (s - s0))
      linarith
    rw [abs_le] at hab
    exact ⟨s, by linarith [hab.1], by linarith [hab.2], hs⟩
  · have h1 : ρ ≤ ρ / α := by
      rw [le_div_iff₀ hα]
      nlinarith [hαd.trans hd]
    have h2 : 0 ≤ 40 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (hρ.trans h1) h2]

/-- Two tubes of the hairbrush that meet far from the axis have nearly coplanar directions. -/
theorem slab_dir (av v aw w az z x y y' n : E3) {δ ρ θ K : ℝ}
    (hnn : ‖n‖ = 1) (hnv : inner ℝ n v = 0) (hnw : inner ℝ n w = 0)
    (hδ : 0 < δ) (hρ : 6 * δ ≤ ρ) (hθ : 0 < θ) (hK0 : 0 ≤ K) (hzv : ‖z - v‖ ≤ 4 * θ)
    (hK : 48 * θ ≤ K * ρ)
    (h1 : x ∈ thickening δ (affineSegment ℝ aw (aw + w)))
    (h2 : x ∈ thickening δ (affineSegment ℝ az (az + z)))
    (h3 : y ∈ thickening δ (affineSegment ℝ aw (aw + w)))
    (h4 : y ∈ thickening δ (affineSegment ℝ av (av + v)))
    (h5 : y' ∈ thickening δ (affineSegment ℝ az (az + z)))
    (h6 : y' ∈ thickening δ (affineSegment ℝ av (av + v)))
    (hfar : ∀ t : ℝ, ρ ≤ ‖x - (av + t • v)‖) : |inner ℝ n z| ≤ K * δ := by
  obtain ⟨s, _, _, r1⟩ := mem_tube.mp h1
  obtain ⟨s1, _, _, r2⟩ := mem_tube.mp h2
  obtain ⟨s0, _, _, r3⟩ := mem_tube.mp h3
  obtain ⟨t0, _, _, r4⟩ := mem_tube.mp h4
  obtain ⟨s2, _, _, r5⟩ := mem_tube.mp h5
  obtain ⟨t1, _, _, r6⟩ := mem_tube.mp h6
  have e1 : (s1 - s2) • z = (s - s0) • w + (t0 - t1) • v +
      (((y' - (az + s2 • z)) - (x - (az + s1 • z))) + ((x - (aw + s • w)) - (y - (aw + s0 • w))) +
        ((y - (av + t0 • v)) - (y' - (av + t1 • v)))) := by
    module
  set R := ((y' - (az + s2 • z)) - (x - (az + s1 • z))) +
    ((x - (aw + s • w)) - (y - (aw + s0 • w))) +
        ((y - (av + t0 • v)) - (y' - (av + t1 • v))) with hR
  have hRn : ‖R‖ ≤ 6 * δ := by
    have n0 := norm_add₃_le (a := (y' - (az + s2 • z)) - (x - (az + s1 • z)))
      (b := (x - (aw + s • w)) - (y - (aw + s0 • w)))
      (c := (y - (av + t0 • v)) - (y' - (av + t1 • v)))
    have n1 := norm_sub_le (y' - (az + s2 • z)) (x - (az + s1 • z))
    have n2 := norm_sub_le (x - (aw + s • w)) (y - (aw + s0 • w))
    have n3 := norm_sub_le (y - (av + t0 • v)) (y' - (av + t1 • v))
    linarith
  have hin : (s1 - s2) * inner ℝ n z = inner ℝ n R := by
    have := congrArg (fun q => inner ℝ n q) e1
    simp only [inner_add_right, real_inner_smul_right, hnv, hnw, mul_zero, zero_add] at this
    exact this
  have hup : |s1 - s2| * |inner ℝ n z| ≤ 6 * δ := by
    rw [← abs_mul, hin]
    have := abs_real_inner_le_norm n R
    rw [hnn, one_mul] at this
    exact this.trans hRn
  have e2 : x - (av + (t1 + (s1 - s2)) • v) = (s1 - s2) • (z - v) +
      (((x - (az + s1 • z)) - (y' - (az + s2 • z))) + (y' - (av + t1 • v))) := by
    module
  have hlow : ρ ≤ |s1 - s2| * (4 * θ) + 3 * δ := by
    refine (hfar (t1 + (s1 - s2))).trans ?_
    rw [e2]
    have n0 := norm_add_le ((s1 - s2) • (z - v))
      (((x - (az + s1 • z)) - (y' - (az + s2 • z))) + (y' - (av + t1 • v)))
    have n1 := norm_add_le ((x - (az + s1 • z)) - (y' - (az + s2 • z))) (y' - (av + t1 • v))
    have n2 := norm_sub_le (x - (az + s1 • z)) (y' - (az + s2 • z))
    rw [norm_smul, Real.norm_eq_abs] at n0
    have n3 := mul_le_mul_of_nonneg_left hzv (abs_nonneg (s1 - s2))
    linarith
  have hσ : ρ ≤ 8 * θ * |s1 - s2| := by linarith
  have h7 : 6 ≤ K * |s1 - s2| := by
    have := mul_le_mul_of_nonneg_left hσ hK0
    have h8 : θ * 48 ≤ θ * (8 * (K * |s1 - s2|)) := by linarith
    have := le_of_mul_le_mul_left h8 hθ
    linarith
  have h9 : 0 < |s1 - s2| := by
    rcases (abs_nonneg (s1 - s2)).eq_or_lt with h | h
    · rw [← h] at h7; linarith
    · exact h
  have h10 : |s1 - s2| * |inner ℝ n z| ≤ |s1 - s2| * (K * δ) := by
    nlinarith [mul_le_mul_of_nonneg_right h7 hδ.le]
  exact le_of_mul_le_mul_left h10 h9

theorem exists_normal (v w : E3) :
    ∃ n : E3, ‖n‖ = 1 ∧ inner ℝ n v = 0 ∧ inner ℝ n w = 0 := by
  classical
  have hf : finrank ℝ (Submodule.span ℝ ({v, w} : Set E3)) ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({v, w} : Finset E3)
    rw [Finset.coe_insert, Finset.coe_singleton] at h
    exact h.trans Finset.card_le_two
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v, w} : Set E3))
  have h3 : finrank ℝ E3 = 3 := by simp
  have hne : (Submodule.span ℝ ({v, w} : Set E3))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, h3] at hadd
    omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Submodule.mem_orthogonal'] at hn
  refine ⟨(‖n‖⁻¹) • n, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn0)]
  · rw [real_inner_smul_left, hn v (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, hn w (Submodule.subset_span (by simp)), mul_zero]

/-- The hairbrush of one tube: tubes that meet the tube of `v` at angle at least `α`. -/
theorem hairbrush (av v : E3) (hv : ‖v‖ = 1) (a : E3 → E3) (Z : E3 → Set E3) (H : Finset E3)
    {δ θ α ρ l K : ℝ} (L : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ 2 ^ L * δ)
    (hθ : 0 < θ) (hα : 0 < α) (hl : 0 < l) (hK : 1 ≤ K) (hρ : 6 * δ ≤ ρ)
    (hρl : 1360 * ρ ≤ l * α) (hKρ : 48 * θ ≤ K * ρ)
    (h1 : ∀ w ∈ H, ‖w‖ = 1) (hd : ∀ w ∈ H, ∀ z ∈ H, ‖w - z‖ ≤ 1 / 5)
    (hdv : ∀ w ∈ H, ‖v - w‖ ≤ 1 / 5)
    (hs : ∀ w ∈ H, ∀ z ∈ H, w ≠ z → δ ≤ ‖w - z‖)
    (hvα : ∀ w ∈ H, α ≤ ‖v - w‖) (hvθ : ∀ w ∈ H, ‖w - v‖ ≤ 4 * θ)
    (hmeet : ∀ w ∈ H, ∃ y, y ∈ thickening δ (affineSegment ℝ av (av + v)) ∧
      y ∈ thickening δ (affineSegment ℝ (a w) (a w + w)))
    (hm : ∀ w ∈ H, MeasurableSet (Z w))
    (hsub : ∀ w ∈ H, Z w ⊆ thickening δ (affineSegment ℝ (a w) (a w + w)))
    (hvol : ∀ w ∈ H, l * δ ^ 2 ≤ volume.real (Z w)) :
    (H.card : ℝ) * (l ^ 2 * δ ^ 2) ≤
      544000 * K * ((L : ℝ) + 1) * volume.real (⋃ w ∈ H, Z w) := by
  classical
  have hρ0 : 0 < ρ := by linarith
  set F : Set E3 := {x | ∃ t : ℝ, ‖x - (av + t • v)‖ < ρ} with hFdef
  have hFm : MeasurableSet F := by
    have e : F = ⋃ t : ℝ, ball (av + t • v) ρ := by
      ext x
      simp [hFdef, dist_eq_norm]
    rw [e]
    exact (isOpen_iUnion fun t => isOpen_ball).measurableSet
  have hZle : ∀ w ∈ H, volume (Z w) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun w hw =>
    (measure_mono (hsub w hw)).trans (tube_vol (a w) w (h1 w hw) hδ hδ1)
  have hZf : ∀ w ∈ H, volume (Z w) ≠ ⊤ := fun w hw =>
    ((hZle w hw).trans_lt ENNReal.ofReal_lt_top).ne
  have hXm : ∀ w ∈ H, MeasurableSet (Z w \ F) := fun w hw => (hm w hw).diff hFm
  have hXf : ∀ w ∈ H, volume (Z w \ F) ≠ ⊤ := fun w hw =>
    measure_ne_top_of_subset Set.diff_subset (hZf w hw)
  have hXvol : ∀ w ∈ H, l / 2 * δ ^ 2 ≤ volume.real (Z w \ F) := by
    intro w hw
    have hnear := near_vol av v (a w) w hv (h1 w hw) ((hdv w hw).trans (by norm_num)) hδ
      (by linarith : δ ≤ ρ) hα (hvα w hw)
    have hnearR : volume.real (thickening δ (affineSegment ℝ (a w) (a w + w)) ∩ F) ≤
        680 * δ ^ 2 * (ρ / α) := ENNReal.toReal_le_of_le_ofReal (by positivity) hnear
    have hnf : volume (thickening δ (affineSegment ℝ (a w) (a w + w)) ∩ F) ≠ ⊤ :=
      (hnear.trans_lt ENNReal.ofReal_lt_top).ne
    have hcov : Z w ⊆ (Z w \ F) ∪ (thickening δ (affineSegment ℝ (a w) (a w + w)) ∩ F) := by
      intro x hx
      by_cases hxF : x ∈ F
      · exact Or.inr ⟨hsub w hw hx, hxF⟩
      · exact Or.inl ⟨hx, hxF⟩
    have hle := (measureReal_mono hcov (measure_union_ne_top (hXf w hw) hnf)).trans
      (measureReal_union_le _ _)
    have h2 : 680 * δ ^ 2 * (ρ / α) ≤ l / 2 * δ ^ 2 := by
      have : ρ / α ≤ l / 1360 := by
        rw [div_le_div_iff₀ hα (by norm_num)]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 680 * δ ^ 2)]
    linarith [hvol w hw]
  have hK0 : 0 ≤ K := by linarith
  have hrow : ∀ w ∈ H, ∑ z ∈ H, volume.real ((Z w \ F) ∩ (Z z \ F)) ≤
      136000 * K * ((L : ℝ) + 1) * δ ^ 2 := by
    intro w hw
    obtain ⟨n, hn1, hnv, hnw⟩ := exists_normal v w
    rw [← Finset.add_sum_erase H _ hw, Set.inter_self]
    have q1 : volume.real (Z w \ F) ≤ 80 * δ ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono Set.diff_subset).trans (hZle w hw))
    set S := (H.erase w).filter fun z => |inner ℝ n z| ≤ K * δ with hSdef
    have hSH : ∀ z ∈ S, z ∈ H ∧ z ≠ w ∧ |inner ℝ n z| ≤ K * δ := by
      intro z hz
      obtain ⟨h, h'⟩ := Finset.mem_filter.mp hz
      exact ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h, h'⟩
    have q2 : ∑ z ∈ H.erase w, volume.real ((Z w \ F) ∩ (Z z \ F)) ≤
        ∑ z ∈ S, 680 * δ ^ 3 * (1 / ‖w - z‖) := by
      rw [hSdef, Finset.sum_filter]
      refine Finset.sum_le_sum fun z hz => ?_
      have hzH := Finset.mem_of_mem_erase hz
      have hzw := Finset.ne_of_mem_erase hz
      rcases ((Z w \ F) ∩ (Z z \ F)).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h, measureReal_empty]
        split_ifs
        · positivity
        · exact le_rfl
      · obtain ⟨y, hy1, hy2⟩ := hmeet w hw
        obtain ⟨y', hy1', hy2'⟩ := hmeet z hzH
        have hfar : ∀ t : ℝ, ρ ≤ ‖x - (av + t • v)‖ := by
          intro t
          by_contra hlt
          exact hx.1.2 ⟨t, not_le.mp hlt⟩
        have hsl := slab_dir av v (a w) w (a z) z x y y' n hn1 hnv hnw hδ hρ hθ hK0
          (hvθ z hzH) hKρ (hsub w hw hx.1.1) (hsub z hzH hx.2.1) hy2 hy1 hy2' hy1' hfar
        rw [if_pos hsl]
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
        exact (measure_mono (Set.inter_subset_inter (Set.diff_subset.trans (hsub w hw))
          (Set.diff_subset.trans (hsub z hzH)))).trans
          (inter_vol (a w) (a z) w z (h1 w hw) (h1 z hzH)
            ((hd w hw z hzH).trans (by norm_num)) hzw.symm hδ)
    have q3 : ∑ z ∈ S, 1 / ‖w - z‖ ≤ 2 * (100 * K) * L / δ := by
      have h := dyadic_lin S (fun z => ‖w - z‖) hδ (by positivity : 0 ≤ 100 * K)
        (fun z hz => hs w hw z (hSH z hz).1 (hSH z hz).2.1.symm)
        (fun r hr => slab_count w n (h1 w hw) hn1 (by rw [real_inner_comm]; exact hnw) S hδ hK
          (fun z hz => h1 z (hSH z hz).1) (fun z hz => hd w hw z (hSH z hz).1)
          (fun z hz => (hSH z hz).2.2)
          (fun z hz z' hz' => hs z (hSH z hz).1 z' (hSH z' hz').1) r hr) L
      refine le_trans (le_of_eq ?_) h
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [if_pos]
      have := hd w hw z (hSH z hz).1
      linarith
    rw [← Finset.mul_sum] at q2
    have q4 : 680 * δ ^ 3 * ∑ z ∈ S, 1 / ‖w - z‖ ≤ 680 * δ ^ 3 * (2 * (100 * K) * L / δ) :=
      mul_le_mul_of_nonneg_left q3 (by positivity)
    have q5 : 680 * δ ^ 3 * (2 * (100 * K) * L / δ) = 136000 * K * L * δ ^ 2 := by
      field_simp
      ring
    have q6 : 80 * δ ^ 2 ≤ 136000 * K * δ ^ 2 := by
      have : 0 ≤ δ ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hK this]
    have q7 : 136000 * K * ((L : ℝ) + 1) * δ ^ 2 =
        136000 * K * L * δ ^ 2 + 136000 * K * δ ^ 2 := by ring
    linarith
  have hB : ∑ w ∈ H, ∑ z ∈ H, volume.real ((Z w \ F) ∩ (Z z \ F)) ≤
      136000 * K * ((L : ℝ) + 1) * (H.card : ℝ) * δ ^ 2 := by
    refine (Finset.sum_le_card_nsmul H _ _ hrow).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    ring
  have hA : (H.card : ℝ) * (l / 2 * δ ^ 2) ≤ ∑ w ∈ H, volume.real (Z w \ F) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hXvol
  have hfin := arith2 (by positivity : (0 : ℝ) < l / 2 * δ ^ 2)
    (by positivity : (0 : ℝ) < 136000 * K * ((L : ℝ) + 1))
    (by positivity : (0 : ℝ) < δ ^ 2) (l2 H (fun w => Z w \ F) hXm hXf) hA hB
  have hUf : volume (⋃ w ∈ H, Z w) ≠ ⊤ :=
    ((measure_biUnion_finset_le H Z).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hZf v hv).lt_top)).ne
  have hUU : volume.real (⋃ w ∈ H, (Z w \ F)) ≤ volume.real (⋃ w ∈ H, Z w) :=
    measureReal_mono (Set.iUnion₂_mono fun w _ => Set.diff_subset) hUf
  have hd2 : 0 < δ ^ 2 := by positivity
  have h5 : δ ^ 2 * ((H.card : ℝ) * (l ^ 2 * δ ^ 2)) ≤
      δ ^ 2 * (544000 * K * ((L : ℝ) + 1) * volume.real (⋃ w ∈ H, (Z w \ F))) := by
    have e : (H.card : ℝ) * (l / 2 * δ ^ 2) ^ 2 =
      δ ^ 2 * ((H.card : ℝ) * (l ^ 2 * δ ^ 2)) / 4 := by ring
    rw [e] at hfin
    linarith
  refine (le_of_mul_le_mul_left h5 hd2).trans ?_
  exact mul_le_mul_of_nonneg_left hUU (by positivity)

open Classical in
/-- The set of directions whose shading contains `x`. -/
noncomputable def pat (V : Finset E3) (Y : E3 → Set E3) (x : E3) : Finset E3 :=
  V.filter fun v => x ∈ Y v

theorem mem_pat {V : Finset E3} {Y : E3 → Set E3} {x v : E3} :
    v ∈ pat V Y x ↔ v ∈ V ∧ x ∈ Y v := by
  classical
  unfold pat
  simp only [Finset.mem_filter]

theorem meas_pat (Y : E3 → Set E3) (V : Finset E3) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (Q : Finset E3 → Prop) : MeasurableSet {x | Q (pat V Y x)} := by
  classical
  induction V using Finset.induction_on generalizing Q with
  | empty =>
    have : ∀ x, pat ∅ Y x = ∅ := by
      intro x
      ext z
      simp [mem_pat]
    simp only [this]
    exact MeasurableSet.const _
  | insert v V hv ih =>
    have h1 := ih (fun w hw => hm w (Finset.mem_insert_of_mem hw))
    have hYv := hm v (Finset.mem_insert_self v V)
    have e : {x | Q (pat (insert v V) Y x)} =
        (Y v ∩ {x | Q (insert v (pat V Y x))}) ∪ ((Y v)ᶜ ∩ {x | Q (pat V Y x)}) := by
      ext x
      by_cases hx : x ∈ Y v
      · have h : pat (insert v V) Y x = insert v (pat V Y x) := by
          ext z
          simp only [mem_pat, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact Or.inl h
            · exact Or.inr ⟨h, h'⟩
          · rintro (rfl | ⟨h, h'⟩)
            · exact ⟨Or.inl rfl, hx⟩
            · exact ⟨Or.inr h, h'⟩
        simp [h, hx]
      · have h : pat (insert v V) Y x = pat V Y x := by
          ext z
          simp only [mem_pat, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact absurd (h ▸ h') hx
            · exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩
            exact ⟨Or.inr h, h'⟩
        simp [h, hx]
    rw [e]
    exact (hYv.inter (h1 fun P => Q (insert v P))).union (hYv.compl.inter (h1 Q))

theorem fam_vol (Y : E3 → Set E3) (V : Finset E3) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset E3)) (hS : ∀ P ∈ S, P.Nonempty) :
    volume.real {x | pat V Y x ∈ S} = ∑ P ∈ S, volume.real {x | pat V Y x = P} := by
  have e : {x | pat V Y x ∈ S} = ⋃ P ∈ S, {x | pat V Y x = P} := by
    ext x
    simp
  have h1 : Set.PairwiseDisjoint (↑S) fun P => {x | pat V Y x = P} := by
    intro P _ P' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    exact (show pat V Y x = P from hx).symm.trans hx'
  have h2 : ∀ P ∈ S, MeasurableSet {x | pat V Y x = P} := by
    intro P _
    exact meas_pat Y V hm fun Q => Q = P
  have h3 : ∀ P ∈ S, volume {x | pat V Y x = P} ≠ ⊤ := by
    intro P hP
    obtain ⟨v, hv⟩ := hS P hP
    by_cases hvV : v ∈ V
    · refine measure_ne_top_of_subset ?_ (hf v hvV)
      intro x hx
      have hx' : pat V Y x = P := hx
      rw [← hx'] at hv
      exact (mem_pat.mp hv).2
    · have : {x | pat V Y x = P} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hvV ?_
        have hx' : pat V Y x = P := hx
        rw [← hx'] at hv
        exact (mem_pat.mp hv).1
      rw [this, measure_empty]
      exact ENNReal.zero_ne_top
  rw [e, measureReal_biUnion_finset h1 h2 h3]

open Classical in
theorem y_eq (Y : E3 → Set E3) (V : Finset E3) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset E3)) (hS : ∀ P ∈ S, P.Nonempty)
    (w : E3) (hw : w ∈ V) :
    volume.real (Y w ∩ {x | pat V Y x ∈ S}) =
      ∑ P ∈ S, if w ∈ P then volume.real {x | pat V Y x = P} else 0 := by
  rw [← Finset.sum_filter, ← fam_vol Y V hm hf _ fun P hP => hS P (Finset.mem_filter.mp hP).1]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_filter, mem_pat]
  tauto

open Classical in
theorem pr_le (Y : E3 → Set E3) (V : Finset E3) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset E3)) (hS : ∀ P ∈ S, P.Nonempty)
    (v w : E3) (hv : v ∈ V) :
    (∑ P ∈ S, if v ∈ P ∧ w ∈ P then volume.real {x | pat V Y x = P} else 0) ≤
      volume.real (Y v ∩ Y w) := by
  rw [← Finset.sum_filter, ← fam_vol Y V hm hf _ fun P hP => hS P (Finset.mem_filter.mp hP).1]
  refine measureReal_mono ?_ (measure_ne_top_of_subset Set.inter_subset_left (hf v hv))
  intro x hx
  simp only [Set.mem_setOf_eq, Finset.mem_filter, mem_pat] at hx
  exact ⟨hx.2.1.2, hx.2.2.2⟩

open Classical in
/-- Mass of a family of patterns on a set of directions. -/
theorem mass_eq (Y : E3 → Set E3) (V : Finset E3) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset E3)) (hS : ∀ P ∈ S, P.Nonempty)
    (W : Finset E3) (hW : W ⊆ V) :
    ∑ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}) =
      ∑ P ∈ S, volume.real {x | pat V Y x = P} * ((W.filter fun w => w ∈ P).card : ℝ) := by
  rw [Finset.sum_congr rfl fun w hw => y_eq Y V hm hf S hS w (hW hw), Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem quarter {n M : ℝ} (hn : 0 < n) : n * (M / (4 * n)) = M / 4 := by
  field_simp

/-- Optimization of the free parameter in the double count. -/
theorem opt_arith {M e n q κ T : ℝ} (he : 0 < e) (hκ : 0 < κ) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → t * M / 4 - t ^ 2 / 6 * e ≤ T) (hT : T * κ ≤ n * (q * e)) :
    M ^ 2 * κ ≤ 32 * e ^ 2 * n * q := by
  have h1 := h (3 * M / (4 * e)) (by positivity)
  have h2 : 3 * M / (4 * e) * M / 4 - (3 * M / (4 * e)) ^ 2 / 6 * e = 3 * M ^ 2 / (32 * e) := by
    field_simp
    ring
  rw [h2] at h1
  have h3 := (mul_le_mul_of_nonneg_right h1 hκ.le).trans hT
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
  have h4 : 0 ≤ M ^ 2 * κ := by positivity
  linarith

open Classical in
/-- Double counting: in a broad family some tube has a large hairbrush. -/
theorem local_bound (S : Finset (Finset E3)) (W : Finset E3) (a : Finset E3 → ℝ)
    (ha : ∀ P, 0 ≤ a P) {α q κ e M : ℝ} (hq : 0 ≤ q) (hκ : 0 < κ)
    (y : E3 → ℝ) (hy : ∀ w, y w = ∑ P ∈ S, if w ∈ P then a P else 0)
    (pr : E3 → E3 → ℝ) (hpr : ∀ v w, pr v w = ∑ P ∈ S, if v ∈ P ∧ w ∈ P then a P else 0)
    (he : e = ∑ P ∈ S, a P) (hM : M = ∑ w ∈ W, y w)
    (hpair : ∀ v ∈ W, ∀ w ∈ W, α ≤ ‖v - w‖ → pr v w ≤ q)
    (hbroad : ∀ P ∈ S, ∀ v ∈ W, v ∈ P →
      8 * (W.filter fun w => w ∈ P ∧ ‖v - w‖ < α).card ≤ (W.filter fun w => w ∈ P).card)
    (hhair : ∀ v ∈ W, ∀ H ⊆ W, (∀ w ∈ H, α ≤ ‖v - w‖ ∧ 0 < pr v w ∧ M ≤ 4 * W.card * y w) →
      (H.card : ℝ) * κ ≤ e) :
    M ^ 2 * κ ≤ 32 * e ^ 2 * W.card * q := by
  have he0 : 0 ≤ e := by rw [he]; exact Finset.sum_nonneg fun P _ => ha P
  have hy0 : ∀ w, 0 ≤ y w := by
    intro w
    rw [hy]
    exact Finset.sum_nonneg fun P _ => by split_ifs <;> [exact ha P; exact le_rfl]
  have hye : ∀ w, y w ≤ e := by
    intro w
    rw [hy, he]
    exact Finset.sum_le_sum fun P _ => by split_ifs <;> [exact le_rfl; exact ha P]
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun w _ => hy0 w
  have hMe : M ≤ W.card * e := by
    rw [hM, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun w _ => hye w
  have hn0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  rcases hM0.eq_or_lt with hMz | hMpos
  · have h0 : 0 ≤ 32 * e ^ 2 * W.card * q :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg e)) hn0) hq
    have h1 : M ^ 2 * κ = 0 := by rw [← hMz, zero_pow two_ne_zero, zero_mul]
    exact h1.le.trans h0
  have hnpos : (0 : ℝ) < W.card := by
    rcases hn0.eq_or_lt with h | h
    · rw [← h, zero_mul] at hMe; linarith
    · exact h
  have hepos : 0 < e := by
    rcases he0.eq_or_lt with h | h
    · rw [← h, mul_zero] at hMe; linarith
    · exact h
  let good : E3 → Prop := fun w => M ≤ 4 * W.card * y w
  let G : E3 → ℝ := fun v => ∑ w ∈ W, if good w ∧ α ≤ ‖v - w‖ then pr v w else 0
  have hup : ∀ v ∈ W, G v * κ ≤ q * e := by
    intro v hv
    set H := W.filter fun w => α ≤ ‖v - w‖ ∧ 0 < pr v w ∧ good w with hH
    have h1 : G v ≤ H.card * q := by
      have : (H.card : ℝ) * q = ∑ w ∈ W, if α ≤ ‖v - w‖ ∧ 0 < pr v w ∧ good w then q else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [this]
      refine Finset.sum_le_sum fun w hw => ?_
      by_cases h2 : good w ∧ α ≤ ‖v - w‖
      · rw [if_pos h2]
        by_cases h3 : 0 < pr v w
        · rw [if_pos ⟨h2.2, h3, h2.1⟩]
          exact hpair v hv w hw h2.2
        · rw [if_neg fun h => h3 h.2.1]
          exact not_lt.mp h3
      · rw [if_neg h2, if_neg fun h => h2 ⟨h.2.2, h.1⟩]
    have h2 := hhair v hv H (Finset.filter_subset _ _) fun w hw => (Finset.mem_filter.mp hw).2
    calc G v * κ ≤ H.card * q * κ := mul_le_mul_of_nonneg_right h1 hκ.le
      _ = q * (H.card * κ) := by ring
      _ ≤ q * e := mul_le_mul_of_nonneg_left h2 hq
  have hupS : (∑ v ∈ W, G v) * κ ≤ W.card * (q * e) := by
    rw [Finset.sum_mul, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hup
  let f : Finset E3 → ℝ := fun P =>
    ∑ v ∈ W, ∑ w ∈ W, if (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0
  have hGf : ∑ v ∈ W, G v = ∑ P ∈ S, a P * f P := by
    have h1 : ∀ v w, (if good w ∧ α ≤ ‖v - w‖ then pr v w else 0) =
        ∑ P ∈ S, a P * (if (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0) := by
      intro v w
      by_cases h : good w ∧ α ≤ ‖v - w‖
      · rw [if_pos h, hpr]
        refine Finset.sum_congr rfl fun P _ => ?_
        by_cases h' : v ∈ P ∧ w ∈ P
        · rw [if_pos h', if_pos ⟨h, h'⟩, mul_one]
        · rw [if_neg h', if_neg fun h2 => h' h2.2, mul_zero]
      · rw [if_neg h]
        symm
        refine Finset.sum_eq_zero fun P _ => ?_
        rw [if_neg fun h2 => h h2.1, mul_zero]
    calc ∑ v ∈ W, G v = ∑ v ∈ W, ∑ w ∈ W, ∑ P ∈ S,
          a P * (if (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => h1 v w
      _ = ∑ v ∈ W, ∑ P ∈ S, ∑ w ∈ W,
          a P * (if (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ P ∈ S, ∑ v ∈ W, ∑ w ∈ W,
          a P * (if (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ P ∈ S, a P * f P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          simp only [f, Finset.mul_sum]
  let m : Finset E3 → ℝ := fun P => ((W.filter fun w => w ∈ P).card : ℝ)
  let b : Finset E3 → ℝ := fun P => ((W.filter fun w => w ∈ P ∧ ¬ good w).card : ℝ)
  have hfm : ∀ P ∈ S, m P * (7 / 8 * m P - b P) ≤ f P := by
    intro P hP
    have h1 : ∀ v ∈ W.filter (fun w => w ∈ P), 7 / 8 * m P - b P ≤
        ∑ w ∈ W, if (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P) then (1 : ℝ) else 0 := by
      intro v hv
      obtain ⟨hvW, hvP⟩ := Finset.mem_filter.mp hv
      rw [Finset.sum_boole]
      have hb := hbroad P hP v hvW hvP
      have hc : (W.filter fun w => w ∈ P).card ≤
          (W.filter fun w => (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P)).card +
          (W.filter fun w => w ∈ P ∧ ¬ good w).card +
          (W.filter fun w => w ∈ P ∧ ‖v - w‖ < α).card := by
        refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        intro w hw
        obtain ⟨hwW, hwP⟩ := Finset.mem_filter.mp hw
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases hg : good w
        · by_cases hα : α ≤ ‖v - w‖
          · exact Or.inl (Or.inl ⟨hwW, ⟨hg, hα⟩, hvP, hwP⟩)
          · exact Or.inr ⟨hwW, hwP, not_le.mp hα⟩
        · exact Or.inl (Or.inr ⟨hwW, hwP, hg⟩)
      have hb1 : (8 : ℝ) * ((W.filter fun w => w ∈ P ∧ ‖v - w‖ < α).card : ℝ) ≤
          ((W.filter fun w => w ∈ P).card : ℝ) := by
        exact_mod_cast hb
      have hb' : (8 : ℝ) * ((W.filter fun w => w ∈ P ∧ ‖v - w‖ < α).card : ℝ) ≤ m P := hb1
      have hc1 : ((W.filter fun w => w ∈ P).card : ℝ) ≤
          ((W.filter fun w => (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P)).card : ℝ) +
          ((W.filter fun w => w ∈ P ∧ ¬ good w).card : ℝ) +
          ((W.filter fun w => w ∈ P ∧ ‖v - w‖ < α).card : ℝ) := by
        exact_mod_cast hc
      have hc' : m P ≤
          ((W.filter fun w => (good w ∧ α ≤ ‖v - w‖) ∧ (v ∈ P ∧ w ∈ P)).card : ℝ) + b P +
          ((W.filter fun w => w ∈ P ∧ ‖v - w‖ < α).card : ℝ) := hc1
      linarith
    have h2 := Finset.card_nsmul_le_sum _ _ _ h1
    rw [nsmul_eq_mul] at h2
    refine h2.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    intro v _ _
    exact Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
  have hf0 : ∀ P, 0 ≤ f P := fun P =>
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => by split_ifs <;> norm_num
  have hflow : ∀ P ∈ S, ∀ t : ℝ, 0 ≤ t → t / 2 * (m P - 2 * b P) - t ^ 2 / 6 ≤ f P := by
    intro P hP t ht
    have hm0 : 0 ≤ m P := Nat.cast_nonneg _
    by_cases h : m P ≤ 2 * b P
    · have h1 : t / 2 * (m P - 2 * b P) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h2 : 0 ≤ t ^ 2 / 6 := by positivity
      linarith [hf0 P]
    · have hb0 : 0 ≤ b P := Nat.cast_nonneg _
      have h1 : m P * (3 / 8 * m P) ≤ m P * (7 / 8 * m P - b P) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0
      have h2 : t / 2 * (m P - 2 * b P) ≤ t / 2 * m P :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 := hfm P hP
      nlinarith [sq_nonneg (3 * m P - 2 * t)]
  have hMm : ∑ P ∈ S, a P * m P = M := by
    rw [hM, Finset.sum_congr rfl fun w _ => hy w, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hbb : ∑ P ∈ S, a P * b P ≤ M / 4 := by
    have h1 : ∑ P ∈ S, a P * b P = ∑ w ∈ W.filter (fun w => ¬ good w), y w := by
      rw [Finset.sum_congr rfl fun w _ => hy w, Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      have h5 : (W.filter fun w => ¬ good w).filter (fun w => w ∈ P) =
          W.filter fun w => w ∈ P ∧ ¬ good w := by
        rw [Finset.filter_filter]
        exact Finset.filter_congr fun w _ => and_comm
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h5]
      exact mul_comm _ _
    rw [h1]
    have h2 : ∀ w ∈ W.filter (fun w => ¬ good w), y w ≤ M / (4 * W.card) := by
      intro w hw
      have h3 : ¬ (M ≤ 4 * W.card * y w) := (Finset.mem_filter.mp hw).2
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
    rw [nsmul_eq_mul]
    have h3 : ((W.filter fun w => ¬ good w).card : ℝ) ≤ W.card :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    exact quarter hnpos
  have hlow : ∀ t : ℝ, 0 ≤ t → t * M / 4 - t ^ 2 / 6 * e ≤ ∑ v ∈ W, G v := by
    intro t ht
    rw [hGf]
    have h1 : ∑ P ∈ S, a P * (t / 2 * (m P - 2 * b P) - t ^ 2 / 6) ≤ ∑ P ∈ S, a P * f P :=
      Finset.sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (hflow P hP t ht) (ha P)
    have h2 : ∑ P ∈ S, a P * (t / 2 * (m P - 2 * b P) - t ^ 2 / 6) =
        t / 2 * ∑ P ∈ S, a P * m P - t * ∑ P ∈ S, a P * b P - t ^ 2 / 6 * ∑ P ∈ S, a P := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      ring
    rw [h2, hMm, ← he] at h1
    have h3 := mul_le_mul_of_nonneg_left hbb ht
    linarith
  exact opt_arith hepos hκ hM0 hlow hupS

theorem net_exists (V : Finset E3) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C ⊆ V, (∀ v ∈ C, ∀ w ∈ C, v ≠ w → θ ≤ ‖v - w‖) ∧ ∀ v ∈ V, ∃ c ∈ C, ‖c - v‖ < θ := by
  classical
  obtain ⟨C, hC, hmax⟩ := Finset.exists_max_image
    (V.powerset.filter fun C => ∀ v ∈ C, ∀ w ∈ C, v ≠ w → θ ≤ ‖v - w‖) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  refine ⟨C, hC.1, hC.2, fun v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  have hvC : v ∉ C := by
    intro h
    have := hcon v h
    rw [sub_self, norm_zero] at this
    linarith
  have h1 := hmax (insert v C) (by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hv hC.1, ?_⟩
    intro x hx z hz hxz
    rw [Finset.mem_insert] at hx hz
    rcases hx with rfl | hx <;> rcases hz with rfl | hz
    · exact absurd rfl hxz
    · rw [norm_sub_rev]; exact hcon z hz
    · exact hcon x hx
    · exact hC.2 x hx z hz hxz)
  rw [Finset.card_insert_of_notMem hvC] at h1
  omega

/-- Choice of the finest scale at which one cap still carries a fixed share of the pattern. -/
theorem sel_exists (V P : Finset E3) (hPV : P ⊆ V) (hP : P.Nonempty)
    (hdiam : ∀ v ∈ V, ∀ w ∈ V, ‖v - w‖ ≤ 1 / 5) (J : ℕ) (θ : ℕ → ℝ) (h0 : θ 0 = 1)
    (C : ℕ → Finset E3) (hC : ∀ j, ∀ v ∈ V, ∃ c ∈ C j, ‖c - v‖ < θ j) :
    ∃ i : (_ : ℕ) × E3, i ∈ (Finset.range (J + 1)).sigma C ∧
      P.card ≤ 8 ^ i.1 * (P.filter fun w => ‖i.2 - w‖ < 2 * θ i.1).card ∧
      (i.1 < J → ∀ v ∈ V, 8 ^ (i.1 + 1) * (P.filter fun w => ‖v - w‖ < θ (i.1 + 1)).card <
        P.card) := by
  classical
  let q : ℕ → Prop := fun j => j = 0 ∨
    ∃ v ∈ V, P.card ≤ 8 ^ j * (P.filter fun w => ‖v - w‖ < θ j).card
  have hq0 : q 0 := Or.inl rfl
  set j := Nat.findGreatest q J with hj
  have hqj : q j := Nat.findGreatest_spec (Nat.zero_le J) hq0
  have hjJ : j ≤ J := Nat.findGreatest_le J
  have hnext : j < J → ∀ v ∈ V, 8 ^ (j + 1) * (P.filter fun w => ‖v - w‖ < θ (j + 1)).card <
      P.card := by
    intro hlt v hv
    by_contra hcon
    exact Nat.findGreatest_is_greatest (P := q) (n := J) (Nat.lt_succ_self j) hlt
      (Or.inr ⟨v, hv, not_lt.mp hcon⟩)
  obtain ⟨c, hc, hcard⟩ : ∃ c ∈ C j,
      P.card ≤ 8 ^ j * (P.filter fun w => ‖c - w‖ < 2 * θ j).card := by
    rcases hqj with h | ⟨v, hv, h⟩
    · rw [h]
      obtain ⟨v, hv⟩ := hP
      obtain ⟨c, hc, hcv⟩ := hC 0 v (hPV hv)
      refine ⟨c, hc, ?_⟩
      rw [pow_zero, one_mul]
      refine Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨hw, ?_⟩
      have e : c - w = (c - v) + (v - w) := by abel
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [h0] at hcv ⊢
      linarith [hdiam v (hPV hv) w (hPV hw)]
    · obtain ⟨c, hc, hcv⟩ := hC j v hv
      refine ⟨c, hc, h.trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun w hw => ?_))⟩
      obtain ⟨hwP, hw⟩ := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨hwP, ?_⟩
      have e : c - w = (c - v) + (v - w) := by abel
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      linarith
  exact ⟨⟨j, c⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjJ), hc⟩,
    hcard, hnext⟩

/-- Final arithmetic in one cap. -/
theorem cell_arith {δ A θ M e n : ℝ} (hδ : 0 < δ) (hA : 10 ^ 6 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (he : 0 ≤ e) (hM : 0 < M)
    (h : M ^ 2 * (δ ^ 2 / (35512320000 * A ^ 9)) ≤ 32 * e ^ 2 * n * (680 * δ ^ 3 * (A / θ)))
    (hlow : 4 / A ^ 2 * n * δ ^ 2 ≤ M) (hup : M ≤ n * (80 * δ ^ 2)) (hn : n ≤ 100 * (θ / δ) ^ 2) :
    Real.sqrt δ * M ≤ A ^ 9 * e := by
  have hA0 : 0 < A := by linarith
  have e1 : M ^ 2 * (δ ^ 2 / (35512320000 * A ^ 9)) * (35512320000 * A ^ 9 * θ / δ ^ 2) =
      M ^ 2 * θ := by field_simp
  have e2 : 32 * e ^ 2 * n * (680 * δ ^ 3 * (A / θ)) * (35512320000 * A ^ 9 * θ / δ ^ 2) =
      772748083200000 * e ^ 2 * n * δ * A ^ 10 := by
    field_simp
    ring
  have h1 : M ^ 2 * θ ≤ 772748083200000 * e ^ 2 * n * δ * A ^ 10 := by
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have h2 : 4 * n * δ ^ 2 ≤ M * A ^ 2 := by
    have : 4 / A ^ 2 * n * δ ^ 2 = 4 * n * δ ^ 2 / A ^ 2 := by ring
    rw [this, div_le_iff₀ (by positivity)] at hlow
    exact hlow
  have h3 : M * (M * θ * δ) ≤ M * (193187020800000 * e ^ 2 * A ^ 12) := by
    have a1 := mul_le_mul_of_nonneg_right h1 hδ.le
    have a2 := mul_le_mul_of_nonneg_left h2
      (by positivity : 0 ≤ 193187020800000 * e ^ 2 * A ^ 10)
    nlinarith
  have h4 : M * θ * δ ≤ 193187020800000 * e ^ 2 * A ^ 12 := le_of_mul_le_mul_left h3 hM
  have h5 : M ≤ 8000 * θ := by
    have a1 : n * (80 * δ ^ 2) ≤ 100 * (θ / δ) ^ 2 * (80 * δ ^ 2) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have a2 : 100 * (θ / δ) ^ 2 * (80 * δ ^ 2) = 8000 * (θ * θ) := by field_simp; norm_num
    have a3 : θ * θ ≤ θ := by nlinarith
    linarith
  have h6 : M ^ 2 * δ ≤ 1545496166400000000 * e ^ 2 * A ^ 12 := by
    have a1 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ M * δ)
    nlinarith
  have h7 : (1545496166400000000 : ℝ) ≤ A ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) hA 6
    refine le_trans (by norm_num) this
  have h8 : M ^ 2 * δ ≤ (A ^ 9 * e) ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ e ^ 2 * A ^ 12)
    calc M ^ 2 * δ ≤ 1545496166400000000 * e ^ 2 * A ^ 12 := h6
      _ = 1545496166400000000 * (e ^ 2 * A ^ 12) := by ring
      _ ≤ A ^ 6 * (e ^ 2 * A ^ 12) := a1
      _ = (A ^ 9 * e) ^ 2 := by ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hδ.le]
  linarith

theorem count2 (u : E3) (V : Finset E3) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (hs : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) (v : E3) (θ : ℝ) (hθ : δ ≤ θ) :
    ((V.filter fun w => ‖v - w‖ < 2 * θ).card : ℝ) ≤ 100 * (θ / δ) ^ 2 := by
  refine (count u V hu hδ hV hs v (2 * θ) (by linarith)).trans (le_of_eq ?_)
  ring

open Classical in
/-- The estimate for the part of the union selected by one scale and one cap. -/
theorem cell {δ A θ : ℝ} (L : ℕ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hA : 10 ^ 6 ≤ A)
    (hL : 1 ≤ 2 ^ L * δ) (hL2 : (L : ℝ) + 1 ≤ A ^ 2) (hθδ : δ ≤ θ) (hθ1 : θ ≤ 1)
    (u : E3) (V : Finset E3) (a : E3 → E3) (Y : E3 → Set E3) (hu : ‖u‖ = 1)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (hs : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖)
    (hdist : ∀ v ∈ V, ∀ w ∈ V, ‖v - w‖ ≤ 1 / 5)
    (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hsub : ∀ v ∈ V, Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v)))
    (hle : ∀ v ∈ V, volume (Y v) ≤ ENNReal.ofReal (80 * δ ^ 2))
    (c : E3) (S : Finset (Finset E3)) (hS : ∀ P ∈ S, P.Nonempty) (hSV : ∀ P ∈ S, P ⊆ V)
    (hbr : 13600 * A ^ 3 * δ ≤ θ → ∀ P ∈ S, ∀ v ∈ V,
      8 * (P.filter fun w => ‖v - w‖ < θ / A).card ≤ (P.filter fun w => ‖c - w‖ < 2 * θ).card)
    (W : Finset E3) (hW : W = V.filter fun w => ‖c - w‖ < 2 * θ) (M e : ℝ)
    (hM : M = ∑ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}))
    (he : e = volume.real {x | pat V Y x ∈ S}) :
    M ≤ 4 / A ^ 2 * W.card * δ ^ 2 ∨ Real.sqrt δ * M ≤ A ^ 9 * e := by
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    ((hle v hv).trans_lt ENNReal.ofReal_lt_top).ne
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hθ : 0 < θ := hδ.trans_le hθδ
  have hWV : W ⊆ V := by rw [hW]; exact Finset.filter_subset _ _
  have hWc : ∀ w ∈ W, ‖c - w‖ < 2 * θ := fun w hw => by
    rw [hW] at hw; exact (Finset.mem_filter.mp hw).2
  have hn : (W.card : ℝ) ≤ 100 * (θ / δ) ^ 2 := by
    rw [hW]; exact count2 u V hu hδ hV hs c θ hθδ
  have hSm : MeasurableSet {x | pat V Y x ∈ S} := meas_pat Y V hm fun Q => Q ∈ S
  have hSf : volume {x | pat V Y x ∈ S} ≠ ⊤ := by
    have h1 : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
      ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
        (hf v hv).lt_top)).ne
    refine measure_ne_top_of_subset ?_ h1
    intro x hx
    obtain ⟨v, hv⟩ := hS _ hx
    exact Set.mem_iUnion₂.mpr ⟨v, (mem_pat.mp hv).1, (mem_pat.mp hv).2⟩
  have he0 : 0 ≤ e := by rw [he]; exact measureReal_nonneg
  have hyle : ∀ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}) ≤ 80 * δ ^ 2 := fun w hw =>
    ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono Set.inter_subset_left).trans (hle w (hWV hw)))
  have hye : ∀ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}) ≤ e := fun w _ => by
    rw [he]; exact measureReal_mono Set.inter_subset_right hSf
  have hup : M ≤ W.card * (80 * δ ^ 2) := by
    rw [hM, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hyle
  have hMe : M ≤ W.card * e := by
    rw [hM, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ hye
  have hM0 : 0 ≤ M := by rw [hM]; exact Finset.sum_nonneg fun w _ => measureReal_nonneg
  by_cases hlow : M ≤ 4 / A ^ 2 * W.card * δ ^ 2
  · exact Or.inl hlow
  refine Or.inr ?_
  have hlow' := not_le.mp hlow
  have hMpos : 0 < M := lt_of_le_of_lt (by positivity) hlow'
  by_cases hsm : 13600 * A ^ 3 * δ ≤ θ
  swap
  · -- few tubes: the trivial bound is enough
    have h1 : θ / δ ≤ 13600 * A ^ 3 := by
      rw [div_le_iff₀ hδ]; exact (not_le.mp hsm).le
    have h2 : (W.card : ℝ) ≤ A ^ 9 := by
      have a1 := pow_le_pow_left₀ (by positivity) h1 2
      have a2 : (18496000000 : ℝ) ≤ A ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hA 3)
      have a3 := mul_le_mul_of_nonneg_right a2 (by positivity : 0 ≤ A ^ 6)
      calc (W.card : ℝ) ≤ 100 * (θ / δ) ^ 2 := hn
        _ ≤ 100 * (13600 * A ^ 3) ^ 2 := by linarith
        _ = 18496000000 * A ^ 6 := by ring
        _ ≤ A ^ 3 * A ^ 6 := a3
        _ = A ^ 9 := by ring
    have h3 : Real.sqrt δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
    have h4 : Real.sqrt δ * M ≤ 1 * M := mul_le_mul_of_nonneg_right h3 hM0
    have h5 := mul_le_mul_of_nonneg_right h2 he0
    linarith
  set aa : Finset E3 → ℝ := fun P => volume.real {x | pat V Y x = P} with haa
  let y : E3 → ℝ := fun w => ∑ P ∈ S, if w ∈ P then aa P else 0
  let pr : E3 → E3 → ℝ := fun v w => ∑ P ∈ S, if v ∈ P ∧ w ∈ P then aa P else 0
  have hyy : ∀ w ∈ W, volume.real (Y w ∩ {x | pat V Y x ∈ S}) = y w := fun w hw =>
    y_eq Y V hm hf S hS w (hWV hw)
  have hprle : ∀ v ∈ W, ∀ w ∈ W, pr v w ≤ volume.real (Y v ∩ Y w) := fun v hv w _ =>
    pr_le Y V hm hf S hS v w (hWV hv)
  have hα : 0 < θ / A := by positivity
  have hne : ∀ v w : E3, θ / A ≤ ‖v - w‖ → v ≠ w := by
    intro v w h hvw
    rw [hvw, sub_self, norm_zero] at h
    linarith
  have key := local_bound S W aa (fun P => measureReal_nonneg) (α := θ / A)
    (q := 680 * δ ^ 3 * (A / θ)) (κ := δ ^ 2 / (35512320000 * A ^ 9)) (e := e) (M := M)
    (by positivity) (by positivity) y (fun _ => rfl) pr (fun _ _ => rfl)
    (by rw [he]; exact fam_vol Y V hm hf S hS)
    (by rw [hM]; exact Finset.sum_congr rfl hyy)
    (by
      intro v hv w hw hvw
      refine (hprle v hv w hw).trans ?_
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine (measure_mono (Set.inter_subset_inter (hsub v (hWV hv)) (hsub w (hWV hw)))).trans ?_
      refine (inter_vol (a v) (a w) v w (hV v (hWV hv)).1 (hV w (hWV hw)).1
        ((hdist v (hWV hv) w (hWV hw)).trans (by norm_num)) (hne v w hvw) hδ).trans ?_
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := one_div_le_one_div_of_le hα hvw
      rwa [one_div_div] at this)
    (by
      intro P hP v hv _
      have h := hbr hsm P hP v (hWV hv)
      have e1 : (W.filter fun w => w ∈ P) = P.filter fun w => ‖c - w‖ < 2 * θ := by
        ext w
        rw [hW]
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h2, h3⟩; exact ⟨⟨hSV P hP h2, h3⟩, h2⟩
      rw [e1]
      refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) h
      intro w hw
      have hw' := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr hw')
    (by
      intro v hv H hHW hH
      have hHV : ∀ w ∈ H, w ∈ V := fun w hw => hWV (hHW hw)
      have hb := hairbrush (a v) v (hV v (hWV hv)).1 a (fun w => Y w ∩ {x | pat V Y x ∈ S}) H
        (δ := δ) (θ := θ) (α := θ / A) (ρ := θ / (1360 * A ^ 3)) (l := 1 / A ^ 2)
        (K := 65280 * A ^ 3) L hδ hδ1 hL hθ hα (by positivity)
        (by
          have := one_le_pow₀ (n := 3) hA1
          linarith)
        (by
          rw [le_div_iff₀ (by positivity)]
          have : 0 ≤ A ^ 3 * δ := by positivity
          linarith)
        (le_of_eq (by field_simp)) (le_of_eq (by field_simp; norm_num))
        (fun w hw => (hV w (hHV w hw)).1)
        (fun w hw z hz => hdist w (hHV w hw) z (hHV z hz))
        (fun w hw => hdist v (hWV hv) w (hHV w hw))
        (fun w hw z hz => hs w (hHV w hw) z (hHV z hz))
        (fun w hw => (hH w hw).1)
        (fun w hw => by
          have e1 : w - v = (c - v) - (c - w) := by abel
          rw [e1]
          have h1 := hWc v hv
          have h2 := hWc w (hHW hw)
          exact (norm_sub_le _ _).trans (by linarith))
        (fun w hw => by
          have h1 := (hH w hw).2.1.trans_le (hprle v hv w (hHW hw))
          rcases (Y v ∩ Y w).eq_empty_or_nonempty with h2 | ⟨x, hx⟩
          · rw [h2, measureReal_empty] at h1
            exact absurd h1 (lt_irrefl _)
          · exact ⟨x, hsub v (hWV hv) hx.1, hsub w (hHV w hw) hx.2⟩)
        (fun w hw => (hm w (hHV w hw)).inter hSm)
        (fun w hw => Set.inter_subset_left.trans (hsub w (hHV w hw)))
        (fun w hw => by
          have h1 := (hH w hw).2.2
          rw [← hyy w (hHW hw)] at h1
          have hnpos : (0 : ℝ) < W.card :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨w, hHW hw⟩)
          have h2 : 4 * (W.card : ℝ) * (1 / A ^ 2 * δ ^ 2) ≤
              4 * (W.card : ℝ) * volume.real (Y w ∩ {x | pat V Y x ∈ S}) := by
            refine le_trans (le_trans (le_of_eq ?_) hlow'.le) h1
            ring
          exact le_of_mul_le_mul_left h2 (by positivity))
      have hU : volume.real (⋃ w ∈ H, (Y w ∩ {x | pat V Y x ∈ S})) ≤ e := by
        rw [he]
        exact measureReal_mono (Set.iUnion₂_subset fun w _ => Set.inter_subset_right) hSf
      have h2 : 544000 * (65280 * A ^ 3) * ((L : ℝ) + 1) *
          volume.real (⋃ w ∈ H, (Y w ∩ {x | pat V Y x ∈ S})) ≤
          544000 * (65280 * A ^ 3) * A ^ 2 * e := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hL2 (by positivity)) hU measureReal_nonneg
          (by positivity)
      have h3 := hb.trans h2
      have h4 := mul_le_mul_of_nonneg_right h3
        (by positivity : 0 ≤ 1 / (35512320000 * A ^ 5))
      have e1 : 544000 * (65280 * A ^ 3) * A ^ 2 * e * (1 / (35512320000 * A ^ 5)) = e := by
        field_simp
        ring
      have e2 : (H.card : ℝ) * ((1 / A ^ 2) ^ 2 * δ ^ 2) * (1 / (35512320000 * A ^ 5)) =
          H.card * (δ ^ 2 / (35512320000 * A ^ 9)) := by
        field_simp
      rw [e1, e2] at h4
      exact h4)
  exact cell_arith hδ hA hθ hθ1 he0 hMpos key hlow'.le hup hn

open Classical in
theorem core {δ A : ℝ} (J : ℕ) (hδ : 0 < δ) (hA : 10 ^ 6 ≤ A) (hAJ : A ^ J * δ = 1)
    (hAB : 1800 * ((J : ℝ) + 1) * 8 ^ J ≤ A)
    (u : E3) (V : Finset E3) (a : E3 → E3) (Y : E3 → Set E3) (hu : ‖u‖ = 1)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (hs : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖)
    (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hsub : ∀ v ∈ V, Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v)))
    (hvol : ∀ v ∈ V, 1 / A * δ ^ 2 ≤ volume.real (Y v)) :
    Real.sqrt δ * ((V.card : ℝ) * δ ^ 2) ≤ A ^ 11 * volume.real (⋃ v ∈ V, Y v) := by
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hδ1 : δ ≤ 1 := by
    have h1 := one_le_pow₀ (n := J) hA1
    nlinarith
  have h8J : (1 : ℝ) ≤ 8 ^ J := one_le_pow₀ (by norm_num)
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hdist : ∀ v ∈ V, ∀ w ∈ V, ‖v - w‖ ≤ 1 / 5 := by
    intro v hv w hw
    have h1 := (hV v hv).2
    have h2 := (hV w hw).2
    rw [mem_closedBall, dist_eq_norm] at h1 h2
    have e : v - w = (v - u) - (w - u) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hle : ∀ v ∈ V, volume (Y v) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun v hv =>
    (measure_mono (hsub v hv)).trans (tube_vol (a v) v (hV v hv).1 hδ hδ1)
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    ((hle v hv).trans_lt ENNReal.ofReal_lt_top).ne
  -- number of dyadic shells
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℕ, 1 ≤ 2 ^ L * δ ∧ (L : ℝ) + 1 ≤ A ^ 2 := by
    refine ⟨⌈A⌉₊ * J, ?_, ?_⟩
    · have h1 : A ≤ 2 ^ ⌈A⌉₊ := by
        refine (Nat.le_ceil A).trans ?_
        exact_mod_cast (Nat.lt_two_pow_self (n := ⌈A⌉₊)).le
      have h2 := pow_le_pow_left₀ hA0.le h1 J
      rw [← pow_mul] at h2
      rw [← hAJ]
      exact mul_le_mul_of_nonneg_right h2 hδ.le
    · have h1 := (Nat.ceil_lt_add_one hA0.le).le
      have h2 : ((⌈A⌉₊ * J : ℕ) : ℝ) ≤ (A + 1) * J := by
        push_cast
        exact mul_le_mul_of_nonneg_right h1 hJ0
      have h3 : 1800 * ((J : ℝ) + 1) ≤ A := by
        refine le_trans ?_ hAB
        exact le_mul_of_one_le_right (by positivity) h8J
      nlinarith
  let θ : ℕ → ℝ := fun j => (1 / A) ^ j
  have hθ0 : ∀ j, 0 < θ j := fun j => by positivity
  have hθ1 : ∀ j, θ j ≤ 1 := fun j =>
    pow_le_one₀ (by positivity) ((div_le_one hA0).mpr hA1)
  have hθJ : θ J = δ := by
    have : θ J = 1 / A ^ J := by simp only [θ, one_div, inv_pow]
    rw [this, div_eq_iff (by positivity)]
    linarith
  have hθs : ∀ j, θ (j + 1) = θ j / A := fun j => by
    simp only [θ, pow_succ]
    ring
  have hθδ : ∀ j, j ≤ J → δ ≤ θ j := fun j hj => by
    rw [← hθJ]
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hA0).mpr hA1) hj
  choose C hCV hCs hCn using fun j => net_exists V (hθ0 j)
  have hsel : ∀ P : Finset E3, P ⊆ V ∧ P.Nonempty →
      ∃ i : (_ : ℕ) × E3, i ∈ (Finset.range (J + 1)).sigma C ∧
      P.card ≤ 8 ^ i.1 * (P.filter fun w => ‖i.2 - w‖ < 2 * θ i.1).card ∧
      (i.1 < J → ∀ v ∈ V, 8 ^ (i.1 + 1) * (P.filter fun w => ‖v - w‖ < θ (i.1 + 1)).card <
        P.card) := fun P hP =>
    sel_exists V P hP.1 hP.2 hdist J θ (pow_zero _) C hCn
  choose! sel hsel1 hsel2 hsel3 using hsel
  set I := (Finset.range (J + 1)).sigma C with hI
  set All := V.powerset.filter fun P => P.Nonempty with hAll
  have hAll' : ∀ P ∈ All, P ⊆ V ∧ P.Nonempty := fun P hP => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hP
    exact ⟨Finset.mem_powerset.mp h1, h2⟩
  have hmaps : ∀ P ∈ All, sel P ∈ I := fun P hP => hsel1 P (hAll' P hP)
  set U := volume.real (⋃ v ∈ V, Y v) with hU
  let aa : Finset E3 → ℝ := fun P => volume.real {x | pat V Y x = P}
  have haa0 : ∀ P, 0 ≤ aa P := fun P => measureReal_nonneg
  let S : ((_ : ℕ) × E3) → Finset (Finset E3) := fun i => All.filter fun P => sel P = i
  have hSne : ∀ i, ∀ P ∈ S i, P.Nonempty := fun i P hP =>
    (hAll' P (Finset.mem_filter.mp hP).1).2
  let W : ((_ : ℕ) × E3) → Finset E3 := fun i => V.filter fun w => ‖i.2 - w‖ < 2 * θ i.1
  let M : ((_ : ℕ) × E3) → ℝ := fun i =>
    ∑ w ∈ W i, volume.real (Y w ∩ {x | pat V Y x ∈ S i})
  let e : ((_ : ℕ) × E3) → ℝ := fun i => volume.real {x | pat V Y x ∈ S i}
  have hAllU : volume.real {x | pat V Y x ∈ All} = U := by
    rw [hU]
    congr 1
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := (hAll' _ h).2
      exact ⟨v, (mem_pat.mp hv).1, (mem_pat.mp hv).2⟩
    · rintro ⟨v, hv, hx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw => (mem_pat.mp hw).1, ?_⟩
      exact ⟨v, mem_pat.mpr ⟨hv, hx⟩⟩
  have hesum : ∑ i ∈ I, e i = U := by
    rw [← hAllU, fam_vol Y V hm hf All fun P hP => (hAll' P hP).2,
      ← Finset.sum_fiberwise_of_maps_to hmaps]
    exact Finset.sum_congr rfl fun i _ => fam_vol Y V hm hf (S i) (hSne i)
  have hT : (V.card : ℝ) * (1 / A * δ ^ 2) ≤ ∑ P ∈ All, aa P * (P.card : ℝ) := by
    have h1 : (V.card : ℝ) * (1 / A * δ ^ 2) ≤ ∑ v ∈ V, volume.real (Y v) := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ hvol
    refine h1.trans (le_of_eq ?_)
    have h2 := mass_eq Y V hm hf All (fun P hP => (hAll' P hP).2) V (Finset.Subset.refl V)
    have h3 : ∀ v ∈ V, volume.real (Y v ∩ {x | pat V Y x ∈ All}) = volume.real (Y v) := by
      intro v hv
      congr 1
      refine Set.inter_eq_left.mpr fun x hx => ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw => (mem_pat.mp hw).1, ?_⟩
      exact ⟨v, mem_pat.mpr ⟨hv, hx⟩⟩
    rw [Finset.sum_congr rfl h3] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun P hP => ?_
    have : V.filter (fun w => w ∈ P) = P := by
      ext w
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(hAll' P hP).1 h, h⟩⟩
    rw [this]
  have hMsum : ∑ P ∈ All, aa P * (P.card : ℝ) ≤ 8 ^ J * ∑ i ∈ I, M i := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : M i = _ := mass_eq Y V hm hf (S i) (hSne i) (W i) (Finset.filter_subset _ _)
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    obtain ⟨hPA, hPi⟩ := Finset.mem_filter.mp hP
    have h2 := hsel2 P (hAll' P hPA)
    rw [hPi] at h2
    have h3 : (W i).filter (fun w => w ∈ P) = P.filter fun w => ‖i.2 - w‖ < 2 * θ i.1 := by
      ext w
      simp only [W, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, h4⟩, h5⟩; exact ⟨h5, h4⟩
      · rintro ⟨h4, h5⟩; exact ⟨⟨(hAll' P hPA).1 h4, h5⟩, h4⟩
    rw [h3]
    have h4 : (P.card : ℝ) ≤ 8 ^ i.1 * ((P.filter fun w => ‖i.2 - w‖ < 2 * θ i.1).card : ℝ) := by
      exact_mod_cast h2
    have h5 : i.1 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hi).1)
    have h6 : (8 : ℝ) ^ i.1 ≤ 8 ^ J := pow_le_pow_right₀ (by norm_num) h5
    have h7 := h4.trans (mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg _))
    calc aa P * (P.card : ℝ) ≤
        aa P * (8 ^ J * ((P.filter fun w => ‖i.2 - w‖ < 2 * θ i.1).card : ℝ)) :=
          mul_le_mul_of_nonneg_left h7 (haa0 P)
      _ = _ := by ring
  have hnsum : ∑ i ∈ I, ((W i).card : ℝ) ≤ 100 * ((J : ℝ) + 1) * V.card := by
    rw [hI, Finset.sum_sigma]
    have h1 : ∀ j ∈ Finset.range (J + 1),
        ∑ c ∈ C j, ((W ⟨j, c⟩).card : ℝ) ≤ 100 * (V.card : ℝ) := by
      intro j _
      have h2 : ∑ c ∈ C j, ((W ⟨j, c⟩).card : ℝ) =
          ∑ w ∈ V, (((C j).filter fun c => ‖w - c‖ < 2 * θ j).card : ℝ) := by
        have h3 : ∀ c, ((W ⟨j, c⟩).card : ℝ) =
            ∑ w ∈ V, if ‖c - w‖ < 2 * θ j then (1 : ℝ) else 0 := fun c =>
          (Finset.sum_boole _ _).symm
        rw [Finset.sum_congr rfl fun c _ => h3 c, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [norm_sub_rev]
      rw [h2]
      have h4 : ∀ w ∈ V, (((C j).filter fun c => ‖w - c‖ < 2 * θ j).card : ℝ) ≤ 100 := by
        intro w _
        have := count2 u (C j) hu (hθ0 j) (fun v hv => hV v (hCV j hv)) (hCs j) w (θ j) le_rfl
        rwa [div_self (hθ0 j).ne', one_pow, mul_one] at this
      refine (Finset.sum_le_card_nsmul _ _ _ h4).trans (le_of_eq ?_)
      rw [nsmul_eq_mul, mul_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [nsmul_eq_mul, Finset.card_range]
    push_cast
    ring
  have hcell : ∀ i ∈ I, Real.sqrt δ * M i ≤
      4 / A ^ 2 * δ ^ 2 * Real.sqrt δ * (W i).card + A ^ 9 * e i := by
    intro i hi
    have hiJ : i.1 ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hi).1)
    have h := cell L hδ hδ1 hA hL hL2 (hθδ i.1 hiJ) (hθ1 i.1) u V a Y hu hV hs hdist hm hsub hle
      i.2 (S i) (hSne i) (fun P hP => (hAll' P (Finset.mem_filter.mp hP).1).1)
      (by
        intro hbig P hP v hv
        obtain ⟨hPA, hPi⟩ := Finset.mem_filter.mp hP
        have hlt : i.1 < J := by
          refine lt_of_le_of_ne hiJ fun h => ?_
          rw [h, hθJ] at hbig
          have : 1 ≤ A ^ 3 := one_le_pow₀ hA1
          nlinarith
        have h2 := hsel2 P (hAll' P hPA)
        have h3 := hsel3 P (hAll' P hPA)
        rw [hPi] at h2 h3
        have h4 := h3 hlt v hv
        rw [hθs, pow_succ, mul_assoc] at h4
        exact (Nat.lt_of_mul_lt_mul_left (h4.trans_le h2)).le)
      (W i) rfl (M i) (e i) rfl rfl
    have he0 : 0 ≤ A ^ 9 * e i := mul_nonneg (by positivity) measureReal_nonneg
    have hn0 : 0 ≤ 4 / A ^ 2 * δ ^ 2 * Real.sqrt δ * ((W i).card : ℝ) := by positivity
    rcases h with h | h
    · have := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg δ)
      have e1 : Real.sqrt δ * (4 / A ^ 2 * ((W i).card : ℝ) * δ ^ 2) =
        4 / A ^ 2 * δ ^ 2 * Real.sqrt δ * (W i).card := by ring
      linarith
    · linarith
  have hsum := Finset.sum_le_sum hcell
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hesum] at hsum
  have hU0 : 0 ≤ U := measureReal_nonneg
  set q := Real.sqrt δ with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg δ
  set X := q * ((V.card : ℝ) * δ ^ 2) with hX
  have hX0 : 0 ≤ X := by positivity
  have g1 : X / A ≤ 8 ^ J * (q * ∑ i ∈ I, M i) := by
    have := mul_le_mul_of_nonneg_left (hT.trans hMsum) hq0
    have e1 : q * ((V.card : ℝ) * (1 / A * δ ^ 2)) = X / A := by rw [hX]; ring
    rw [e1] at this
    linarith
  have g2 : q * ∑ i ∈ I, M i ≤ 400 * ((J : ℝ) + 1) / A ^ 2 * X + A ^ 9 * U := by
    refine hsum.trans (add_le_add ?_ le_rfl)
    refine (mul_le_mul_of_nonneg_left hnsum (by positivity)).trans (le_of_eq ?_)
    rw [hX]
    ring
  have g3 : X / A ≤ 8 ^ J * (400 * ((J : ℝ) + 1) / A ^ 2 * X + A ^ 9 * U) :=
    g1.trans (mul_le_mul_of_nonneg_left g2 (by positivity))
  have g4 := mul_le_mul_of_nonneg_right g3 (by positivity : 0 ≤ A ^ 2)
  have e4 : X / A * A ^ 2 = X * A := by field_simp
  have e5 : 8 ^ J * (400 * ((J : ℝ) + 1) / A ^ 2 * X + A ^ 9 * U) * A ^ 2 =
      400 * ((J : ℝ) + 1) * 8 ^ J * X + 8 ^ J * (A ^ 11 * U) := by field_simp
  rw [e4, e5] at g4
  have g5 := mul_le_mul_of_nonneg_right hAB hX0
  have h8A : (8 : ℝ) ^ J ≤ A / 1800 := by
    have : 0 ≤ (J : ℝ) * 8 ^ J := by positivity
    linarith
  have g6 := mul_le_mul_of_nonneg_right h8A (by positivity : 0 ≤ A ^ 11 * U)
  have g7 : A * X ≤ A * (A ^ 11 * U) := by
    have : 0 ≤ A * (A ^ 11 * U) := by positivity
    linarith
  exact le_of_mul_le_mul_left g7 hA0

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2

open MeasureTheory Metric OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro ε hε
  have hg : 0 < ε - 1 / 2 := by linarith
  obtain ⟨J0, hJ0⟩ := exists_nat_ge (11 / (ε - 1 / 2))
  set J : ℕ := J0 + 1 with hJdef
  have hJne : J ≠ 0 := Nat.succ_ne_zero _
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hJne)
  have hη : (0 : ℝ) < (J : ℝ)⁻¹ := inv_pos.mpr hJpos
  have hJ11 : 11 * (J : ℝ)⁻¹ ≤ ε - 1 / 2 := by
    have h1 : 11 / (ε - 1 / 2) ≤ J := by
      refine hJ0.trans ?_
      rw [hJdef]
      push_cast
      linarith
    rw [div_le_iff₀ hg] at h1
    rw [← div_eq_mul_inv, div_le_iff₀ hJpos]
    linarith
  set A0 : ℝ := 10 ^ 6 + 1800 * ((J : ℝ) + 1) * 8 ^ J with hA0def
  have hA0pos : 0 < A0 := by positivity
  refine ⟨(J : ℝ)⁻¹, hη, (A0⁻¹) ^ J, by positivity, ?_⟩
  intro δ hδ hlt u V a Y hu hV hs _ hY _
  set p : ℝ := δ ^ ((J : ℝ)⁻¹) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hδ _
  have hpJ : p ^ J = δ := Real.rpow_inv_natCast_pow hδ.le hJne
  have hpA : p ≤ A0⁻¹ := by
    have h1 := Real.rpow_le_rpow hδ.le hlt.le hη.le
    rwa [Real.pow_rpow_inv_natCast (by positivity) hJne] at h1
  have hAA : A0 ≤ p⁻¹ := (le_inv_comm₀ hp0 hA0pos).mp hpA
  have hBpos : 0 ≤ 1800 * ((J : ℝ) + 1) * 8 ^ J := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [← hpJ]
    refine pow_le_one₀ hp0.le (hpA.trans ?_)
    refine inv_le_one_of_one_le₀ ?_
    rw [hA0def]
    linarith
  have hle : ∀ v ∈ V, volume (Y v) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun v hv =>
    (measure_mono (hY v hv).2.1).trans (tube_vol (a v) v (hV v hv).1 hδ hδ1)
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    ((hle v hv).trans_lt ENNReal.ofReal_lt_top).ne
  have hc := core (A := p⁻¹) J hδ (by linarith) (by rw [inv_pow, hpJ]; exact inv_mul_cancel₀ hδ.ne')
    (by linarith) u V a Y hu hV hs (fun v hv => (hY v hv).1) (fun v hv => (hY v hv).2.1)
    (fun v hv => by
      rw [one_div, inv_inv]
      exact (ENNReal.ofReal_le_iff_le_toReal (hf v hv)).mp (hY v hv).2.2)
  have hUf : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
    ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne
  rw [ENNReal.ofReal_le_iff_le_toReal hUf]
  change _ ≤ volume.real (⋃ v ∈ V, Y v)
  have hexp : δ ^ ε ≤ p ^ 11 * Real.sqrt δ := by
    have h1 : p ^ 11 * Real.sqrt δ = δ ^ (11 * (J : ℝ)⁻¹ + 1 / 2) := by
      rw [Real.rpow_add hδ, ← Real.sqrt_eq_rpow, hp, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
      congr 2
      push_cast
      ring
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ p ^ 11)
  have h3 : p ^ 11 * (p⁻¹ ^ 11 * volume.real (⋃ v ∈ V, Y v)) = volume.real (⋃ v ∈ V, Y v) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow, one_mul]
  rw [h3] at h2
  refine le_trans ?_ h2
  have h4 := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ (V.card : ℝ) * δ ^ 2)
  calc δ ^ ε * (V.card : ℝ) * δ ^ 2 = δ ^ ε * ((V.card : ℝ) * δ ^ 2) := by ring
    _ ≤ p ^ 11 * Real.sqrt δ * ((V.card : ℝ) * δ ^ 2) := h4
    _ = p ^ 11 * (Real.sqrt δ * ((V.card : ℝ) * δ ^ 2)) := by ring
