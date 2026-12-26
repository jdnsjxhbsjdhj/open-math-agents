import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sparse regime N * delta <= 1 of the Wolff range: L2 (Cordoba) argument with a sharper row count.
-- Tube lemmas adapted from the accepted proof of Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H1.

namespace OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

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

/-- Dyadic summation of inverse distances. -/
theorem dyadic {ι : Type*} (s : Finset ι) (d : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i ∈ s, δ ≤ d i)
    (hc : ∀ r, δ ≤ r → ((s.filter fun i => d i < r).card : ℝ) ≤ 25 * (r / δ) ^ 2) (J : ℕ) :
    ∑ i ∈ s, (if d i < 2 ^ J * δ then 1 / d i else 0) ≤ 100 * 2 ^ J / δ := by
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
        25 * (2 ^ (J + 1) * δ / δ) ^ 2 * (1 / (2 ^ J * δ)) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 : 25 * (2 ^ (J + 1) * δ / δ) ^ 2 * (1 / (2 ^ J * δ)) = 100 * 2 ^ J / δ := by
      field_simp
      ring
    have h7 : 100 * 2 ^ (J + 1) / δ = 100 * 2 ^ J / δ + 100 * 2 ^ J / δ := by
      rw [pow_succ]; ring
    rw [h7]
    rw [h6] at h5
    exact add_le_add ih h5

theorem inv_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : ∀ i ∈ s, δ ≤ d i) (hd1 : ∀ i ∈ s, d i < 1)
    (hc : ∀ r, δ ≤ r → ((s.filter fun i => d i < r).card : ℝ) ≤ 25 * (r / δ) ^ 2) :
    ∑ i ∈ s, 1 / d i ≤ 200 / δ ^ 2 := by
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near (one_le_one_div hδ hδ1) (one_lt_two (α := ℝ))
  have h := dyadic s d hδ hd hc (J + 1)
  rw [div_lt_iff₀ hδ] at hJ2
  rw [le_div_iff₀ hδ] at hJ1
  have e : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / d i else 0) = ∑ i ∈ s, 1 / d i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos ((hd1 i hi).trans hJ2)]
  rw [e] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ hδ (by positivity), pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hJ1 hδ.le]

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

/-- Choice of the parameter: abstract arithmetic. -/
theorem arith {n U A B C P δ : ℝ} (hδ : 0 < δ) (hP : 0 < P) (hC : 0 < C)
    (hl2 : ∀ l : ℝ, 2 * l * A ≤ B + l ^ 2 * U) (hA : n * (P * δ ^ 2) ≤ A) (hB : B ≤ C * n * δ) :
    n * (P ^ 2 * δ ^ 3) ≤ C * U := by
  have h := hl2 (C / (P * δ))
  have hl : 0 < C / (P * δ) := by positivity
  have h1 : 2 * (C / (P * δ)) * (n * (P * δ ^ 2)) ≤ 2 * (C / (P * δ)) * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have e1 : 2 * (C / (P * δ)) * (n * (P * δ ^ 2)) = 2 * (C * n * δ) := by field_simp
  have h2 : C * n * δ ≤ (C / (P * δ)) ^ 2 * U := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (P * δ) ^ 2 / C by positivity)
  have e2 : (P * δ) ^ 2 / C * (C * n * δ) = n * (P ^ 2 * δ ^ 3) := by field_simp
  have e3 : (P * δ) ^ 2 / C * ((C / (P * δ)) ^ 2 * U) = C * U := by field_simp
  rwa [e2, e3] at h3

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

/-- Sharper row count when the number of directions is at most `1 / δ`:
near terms by dyadic shells up to `√δ`, far terms bounded by `1 / √δ` each. -/
theorem inv_sum2 {ι : Type*} (s : Finset ι) (d : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : ∀ i ∈ s, δ ≤ d i) (hN : (s.card : ℝ) * δ ≤ 1)
    (hc : ∀ r, δ ≤ r → ((s.filter fun i => d i < r).card : ℝ) ≤ 25 * (r / δ) ^ 2) :
    ∑ i ∈ s, 1 / d i ≤ 201 / (δ * Real.sqrt δ) := by
  set q := Real.sqrt δ with hqdef
  have hq0 : 0 < q := Real.sqrt_pos.mpr hδ
  have hqq : q * q = δ := Real.mul_self_sqrt hδ.le
  have hq1 : q ≤ 1 := by nlinarith
  have hqd : δ ≤ q := by nlinarith [mul_le_mul_of_nonneg_left hq1 hq0.le]
  have hx : 1 ≤ q / δ := by rw [le_div_iff₀ hδ]; linarith
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near hx (one_lt_two (α := ℝ))
  have h := dyadic s d hδ hd hc (J + 1)
  rw [div_lt_iff₀ hδ] at hJ2
  rw [le_div_iff₀ hδ] at hJ1
  have hsplit : ∑ i ∈ s, 1 / d i = ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 1 / d i else 0) +
      ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 0 else 1 / d i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hfar : ∑ i ∈ s, (if d i < 2 ^ (J + 1) * δ then 0 else 1 / d i) ≤ ∑ _i ∈ s, 1 / q := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h'
    · positivity
    · exact one_div_le_one_div_of_le hq0 (hJ2.le.trans (not_lt.mp h'))
  rw [Finset.sum_const, nsmul_eq_mul] at hfar
  have hnear : 100 * 2 ^ (J + 1) / δ ≤ 200 / (δ * q) := by
    rw [div_le_div_iff₀ hδ (by positivity), pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hJ1 (by positivity : (0 : ℝ) ≤ 200 * q)]
  have hfar2 : (s.card : ℝ) * (1 / q) ≤ 1 / (δ * q) := by
    rw [mul_one_div, div_le_div_iff₀ hq0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hN hq0.le]
  have e : (201 : ℝ) / (δ * q) = 200 / (δ * q) + 1 / (δ * q) := by ring
  rw [hsplit, e]
  linarith

end OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

open MeasureTheory Metric OMA.P_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro ε hε
  have hη : 0 < (2 * ε - 1) / 8 := by linarith
  have he4 : 0 < (2 * ε - 1) / 4 := by linarith
  refine ⟨(2 * ε - 1) / 8, hη, min 1 ((1 / 136760 : ℝ) ^ (4 / (2 * ε - 1))),
    lt_min one_pos (by positivity), ?_⟩
  intro δ hδ hlt u V a Y hu hV hs _ hY hN
  have hδ1 : δ < 1 := hlt.trans_le (min_le_left _ _)
  have hδ2 : δ < (1 / 136760 : ℝ) ^ (4 / (2 * ε - 1)) := hlt.trans_le (min_le_right _ _)
  have hsmall : δ ^ ((2 * ε - 1) / 4) ≤ 1 / 136760 := by
    calc δ ^ ((2 * ε - 1) / 4) ≤ ((1 / 136760 : ℝ) ^ (4 / (2 * ε - 1))) ^ ((2 * ε - 1) / 4) :=
          Real.rpow_le_rpow hδ.le hδ2.le he4.le
      _ = 1 / 136760 := by
          rw [← Real.rpow_mul (by norm_num)]
          have h0 : 2 * ε - 1 ≠ 0 := by linarith
          have : 4 / (2 * ε - 1) * ((2 * ε - 1) / 4) = 1 := by field_simp
          rw [this, Real.rpow_one]
  set P : ℝ := δ ^ ((2 * ε - 1) / 8) with hPdef
  have hP : 0 < P := Real.rpow_pos_of_pos hδ _
  set q : ℝ := Real.sqrt δ with hqdef
  have hq0 : 0 < q := Real.sqrt_pos.mpr hδ
  have hqq : q * q = δ := Real.mul_self_sqrt hδ.le
  have hq1 : q ≤ 1 := by nlinarith
  have hqd : δ ≤ q := by nlinarith [mul_le_mul_of_nonneg_left hq1 hq0.le]
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hYle : ∀ v ∈ V, volume (Y v) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun v hv =>
    (measure_mono (hY v hv).2.1).trans (tube_vol (a v) v (hV v hv).1 hδ hδ1.le)
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    ((hYle v hv).trans_lt ENNReal.ofReal_lt_top).ne
  have hdist : ∀ v ∈ V, ∀ w ∈ V, ‖v - w‖ ≤ 1 / 5 := by
    intro v hv w hw
    have h1 := (hV v hv).2
    have h2 := (hV w hw).2
    rw [mem_closedBall, dist_eq_norm] at h1 h2
    have e : v - w = (v - u) - (w - u) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  have hA : (V.card : ℝ) * (P * δ ^ 2) ≤ ∑ v ∈ V, volume.real (Y v) := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun v hv => ?_
    exact (ENNReal.ofReal_le_iff_le_toReal (hf v hv)).mp (hY v hv).2.2
  have hrow : ∀ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) ≤ 136760 * (δ * q) := by
    intro v hv
    rw [← Finset.add_sum_erase V _ hv, Set.inter_self]
    have h1 : volume.real (Y v) ≤ 80 * δ ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hYle v hv)
    have h2 : ∑ w ∈ V.erase v, volume.real (Y v ∩ Y w) ≤
        ∑ w ∈ V.erase v, 680 * δ ^ 3 * (1 / ‖v - w‖) := by
      refine Finset.sum_le_sum fun w hw => ?_
      have hwV := Finset.mem_of_mem_erase hw
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      exact (measure_mono (Set.inter_subset_inter (hY v hv).2.1 (hY w hwV).2.1)).trans
        (inter_vol (a v) (a w) v w (hV v hv).1 (hV w hwV).1
          ((hdist v hv w hwV).trans (by norm_num)) (Finset.ne_of_mem_erase hw).symm hδ)
    have hNe : ((V.erase v).card : ℝ) * δ ≤ 1 := by
      have hc : ((V.erase v).card : ℝ) ≤ (V.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_erase_le)
      nlinarith [mul_le_mul_of_nonneg_right hc hδ.le]
    have h3 : ∑ w ∈ V.erase v, 1 / ‖v - w‖ ≤ 201 / (δ * q) := by
      refine inv_sum2 (V.erase v) (fun w => ‖v - w‖) hδ hδ1.le ?_ hNe ?_
      · intro w hw
        exact hs v hv w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
      · intro r hr
        refine le_trans ?_ (count u V hu hδ hV hs v r hr)
        exact Nat.cast_le.mpr (Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.erase_subset _ _)))
    rw [← Finset.mul_sum] at h2
    have h4 : 680 * δ ^ 3 * ∑ w ∈ V.erase v, 1 / ‖v - w‖ ≤ 680 * δ ^ 3 * (201 / (δ * q)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 680 * δ ^ 3 * (201 / (δ * q)) = 136680 * (δ * q) := by
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      linear_combination (-136680 * δ ^ 2) * hqq
    have h6 : δ ^ 2 ≤ δ * q := by nlinarith [mul_le_mul_of_nonneg_left hqd hδ.le]
    linarith
  have hB : ∑ v ∈ V, ∑ w ∈ V, volume.real (Y v ∩ Y w) ≤ 136760 * (V.card : ℝ) * (δ * q) := by
    refine (Finset.sum_le_card_nsmul V _ _ hrow).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
    ring
  have hfin := arith2 (by positivity : (0 : ℝ) < P * δ ^ 2) (by norm_num : (0 : ℝ) < 136760)
    (by positivity : (0 : ℝ) < δ * q) (l2 V Y hm hf) hA hB
  have hUf : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
    ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne
  rw [ENNReal.ofReal_le_iff_le_toReal hUf]
  change _ ≤ volume.real (⋃ v ∈ V, Y v)
  set U : ℝ := volume.real (⋃ v ∈ V, Y v) with hUdef
  have hX : (V.card : ℝ) * P ^ 2 * q * δ ^ 2 * (δ * q) = (V.card : ℝ) * (P * δ ^ 2) ^ 2 := by
    linear_combination ((V.card : ℝ) * P ^ 2 * δ ^ 3) * hqq
  have hX2 : (V.card : ℝ) * P ^ 2 * q * δ ^ 2 ≤ 136760 * U := by
    have h7 : (V.card : ℝ) * P ^ 2 * q * δ ^ 2 * (δ * q) ≤ (136760 * U) * (δ * q) := by
      rw [hX]; linarith
    exact le_of_mul_le_mul_right h7 (by positivity)
  have hexp : δ ^ ε = P ^ 2 * q * δ ^ ((2 * ε - 1) / 4) := by
    rw [hPdef, hqdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le,
      ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    push_cast
    ring
  have hq : 0 ≤ (V.card : ℝ) * P ^ 2 * q * δ ^ 2 := by positivity
  have h8 := mul_le_mul_of_nonneg_left hsmall hq
  rw [hexp]
  have e : P ^ 2 * q * δ ^ ((2 * ε - 1) / 4) * (V.card : ℝ) * δ ^ 2 =
      (V.card : ℝ) * P ^ 2 * q * δ ^ 2 * δ ^ ((2 * ε - 1) / 4) := by ring
  rw [e]
  linarith
