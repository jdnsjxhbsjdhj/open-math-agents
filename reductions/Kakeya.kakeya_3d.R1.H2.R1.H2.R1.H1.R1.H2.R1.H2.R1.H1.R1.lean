import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @bigdegenenergy

/-!
Transversal versus plany split of the sticky case

- `H1`: trilinear Kakeya estimate with a power loss. For tubes in `R^3`, the integral of the
  square root of the number of `δ^κ`-transversal triples through a point is at most
  `δ^(-ε) (δ^2 N)^(3/2)`. This is the Bennett-Carbery-Tao / Guth multilinear Kakeya inequality
  (L. Guth, A short proof of the multilinear Kakeya inequality, arXiv:1409.4683), after a
  decomposition of the directions into small caps. It does not use stickiness.
- `H2`: the sticky estimate for plany families: the directions of the shaded tubes through a point
  `x` lie within `δ^κ` of the plane normal to `n x`, with `n` measurable. This is the structured
  (plany) case of Wang-Zahl, Sticky Kakeya sets and the sticky Kakeya conjecture, arXiv:2210.09581.
- `main`: split the points of the union by whether at least half of the triples of tubes are
  transversal. If the transversal points carry half of the mass, `H1` and an interpolation give the
  estimate. Otherwise a quarter of the tubes through each remaining point lie near one plane
  (`plane_exists`); cut the shadings accordingly, keep the tubes with a dense cut shading, and
  restore stickiness by removal of thin cells (`peel_cells`, `cells_le`, `resticky`), then use `H2`.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1 (mem_tube)
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1 (log_absorb)

/-- Trilinear (transversal) Kakeya estimate with an arbitrarily small power loss: the square root
of the number of transversal triples of tubes through a point has the expected integral. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (Real.sqrt
        ({p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
          (p.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ (a p.1) (a p.1 + p.1))) ∧
          (p.2.1 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ (a p.2.1) (a p.2.1 + p.2.1))) ∧
          (p.2.2 ∈ V ∧ x ∈ Metric.thickening δ (affineSegment ℝ (a p.2.2) (a p.2.2 + p.2.2))) ∧
          δ ^ κ ≤ |(p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2|}.ncard : ℝ)) ≤
        ENNReal.ofReal (δ ^ (-ε) * Real.sqrt ((δ ^ 2 * (V.card : ℝ)) ^ 3))

/-- Plany sticky case: the sticky estimate when, in addition, the directions of the shaded tubes
through each point lie within `δ ^ κ` of a plane that depends measurably on the point. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ κ : ℝ, 0 < κ →
  ∃ ζ : ℝ, 0 < ζ ∧ ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
      (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ Metric.closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ Metric.thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
        ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
      (∀ v ∈ V, ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j →
        δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
          ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ)) →
      Measurable n → (∀ x, ‖n x‖ = 1) →
      (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) →
      ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)


theorem vol_ball_le (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) : volume (ball x r) ≤ ENNReal.ofReal (5 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 ≤ r ^ 3 := by positivity
  nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left Real.pi_lt_d2.le h3]

/-- Volume of a piece of a tube with parameters in an interval of length `L`. -/
theorem piece (a v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) {δ L t0 : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) (S : Set (EuclideanSpace ℝ (Fin 3)))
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

theorem tube_vol (a v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) :
    volume (thickening δ (affineSegment ℝ a (a + v))) ≤ ENNReal.ofReal (80 * δ ^ 2) := by
  refine (piece a v hv (L := 1) (t0 := 0) hδ zero_le_one _ ?_).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · intro x hx
    obtain ⟨t, h0, h1, h⟩ := mem_tube.mp hx
    exact ⟨t, h0, by linarith, h⟩
  · have hd2 : 0 ≤ 40 * δ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hd2]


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
theorem proj_lower (u v w : EuclideanSpace ℝ (Fin 3)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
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

theorem count (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3))) (hu : ‖u‖ = 1) {δ : ℝ} (hδ : 0 < δ)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (hs : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr : δ ≤ r) :
    ((V.filter fun w => ‖v - w‖ < r).card : ℝ) ≤ 25 * (r / δ) ^ 2 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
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

theorem exists_normal (v w : EuclideanSpace ℝ (Fin 3)) :
    ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧ inner ℝ n v = 0 ∧ inner ℝ n w = 0 := by
  classical
  have hf : finrank ℝ (Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin 3)))) ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ) ({v, w} : Finset (EuclideanSpace ℝ (Fin 3)))
    rw [Finset.coe_insert, Finset.coe_singleton] at h
    exact h.trans Finset.card_le_two
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin 3))))
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hne : (Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin 3))))ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot, h3] at hadd
    omega
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Submodule.mem_orthogonal'] at hn
  refine ⟨(‖n‖⁻¹) • n, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn0)]
  · rw [real_inner_smul_left, hn v (Submodule.subset_span (by simp)), mul_zero]
  · rw [real_inner_smul_left, hn w (Submodule.subset_span (by simp)), mul_zero]


/-- The set of directions whose shading contains `x`. -/
theorem pat_ex : ∃ f : Finset (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3) → Finset (EuclideanSpace ℝ (Fin 3)),
    ∀ (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (x v : EuclideanSpace ℝ (Fin 3)), v ∈ f V Y x ↔ v ∈ V ∧ x ∈ Y v := by
  classical
  exact ⟨fun V Y x => V.filter fun v => x ∈ Y v, fun V Y x v => Finset.mem_filter⟩

theorem mem_pat {V : Finset (EuclideanSpace ℝ (Fin 3))} {Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))} {x v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ Classical.choose pat_ex V Y x ↔ v ∈ V ∧ x ∈ Y v := Classical.choose_spec pat_ex V Y x v

theorem meas_pat (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (Q : Finset (EuclideanSpace ℝ (Fin 3)) → Prop) : MeasurableSet {x | Q (Classical.choose pat_ex V Y x)} := by
  classical
  induction V using Finset.induction_on generalizing Q with
  | empty =>
    have : ∀ x, Classical.choose pat_ex ∅ Y x = ∅ := by
      intro x
      ext z
      simp [mem_pat]
    simp only [this]
    exact MeasurableSet.const _
  | insert v V hv ih =>
    have h1 := ih (fun w hw => hm w (Finset.mem_insert_of_mem hw))
    have hYv := hm v (Finset.mem_insert_self v V)
    have e : {x | Q (Classical.choose pat_ex (insert v V) Y x)} =
        (Y v ∩ {x | Q (insert v (Classical.choose pat_ex V Y x))}) ∪ ((Y v)ᶜ ∩ {x | Q (Classical.choose pat_ex V Y x)}) := by
      ext x
      by_cases hx : x ∈ Y v
      · have h : Classical.choose pat_ex (insert v V) Y x = insert v (Classical.choose pat_ex V Y x) := by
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
      · have h : Classical.choose pat_ex (insert v V) Y x = Classical.choose pat_ex V Y x := by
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

theorem fam_vol (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset (EuclideanSpace ℝ (Fin 3)))) (hS : ∀ P ∈ S, P.Nonempty) :
    volume.real {x | Classical.choose pat_ex V Y x ∈ S} = ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} := by
  have e : {x | Classical.choose pat_ex V Y x ∈ S} = ⋃ P ∈ S, {x | Classical.choose pat_ex V Y x = P} := by
    ext x
    simp
  have h1 : Set.PairwiseDisjoint (↑S) fun P => {x | Classical.choose pat_ex V Y x = P} := by
    intro P _ P' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    exact (show Classical.choose pat_ex V Y x = P from hx).symm.trans hx'
  have h2 : ∀ P ∈ S, MeasurableSet {x | Classical.choose pat_ex V Y x = P} := by
    intro P _
    exact meas_pat Y V hm fun Q => Q = P
  have h3 : ∀ P ∈ S, volume {x | Classical.choose pat_ex V Y x = P} ≠ ⊤ := by
    intro P hP
    obtain ⟨v, hv⟩ := hS P hP
    by_cases hvV : v ∈ V
    · refine measure_ne_top_of_subset ?_ (hf v hvV)
      intro x hx
      have hx' : Classical.choose pat_ex V Y x = P := hx
      rw [← hx'] at hv
      exact (mem_pat.mp hv).2
    · have : {x | Classical.choose pat_ex V Y x = P} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx => hvV ?_
        have hx' : Classical.choose pat_ex V Y x = P := hx
        rw [← hx'] at hv
        exact (mem_pat.mp hv).1
      rw [this, measure_empty]
      exact ENNReal.zero_ne_top
  rw [e, measureReal_biUnion_finset h1 h2 h3]

open Classical in
theorem y_eq (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset (EuclideanSpace ℝ (Fin 3)))) (hS : ∀ P ∈ S, P.Nonempty)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : w ∈ V) :
    volume.real (Y w ∩ {x | Classical.choose pat_ex V Y x ∈ S}) =
      ∑ P ∈ S, if w ∈ P then volume.real {x | Classical.choose pat_ex V Y x = P} else 0 := by
  rw [← Finset.sum_filter, ← fam_vol Y V hm hf _ fun P hP => hS P (Finset.mem_filter.mp hP).1]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_filter, mem_pat]
  tauto


theorem inner3 (v w : EuclideanSpace ℝ (Fin 3)) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unit3 {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
  rw [← inner3, real_inner_self_eq_norm_sq, hv, one_pow]

/-- For a unit vector `v` and a unit vector `w`, either the slab normal to `v × w` catches all `z`
with a small triple product, or `w` is close to `v`. -/
theorem plane_pair (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 < s) :
    ∃ n0 : EuclideanSpace ℝ (Fin 3), ‖n0‖ = 1 ∧ ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 →
      |inner ℝ w n0| ≤ s ∨ ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧ ∀ z : EuclideanSpace ℝ (Fin 3), |((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2)| < s ^ 2 → |inner ℝ z n| ≤ s := by
  obtain ⟨n0, h1, h2, -⟩ := exists_normal v v
  refine ⟨n0, h1, fun w hw => ?_⟩
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![v 1 * w 2 - v 2 * w 1, v 2 * w 0 - v 0 * w 2, v 0 * w 1 - v 1 * w 0]
    with hc
  have c0 : c 0 = v 1 * w 2 - v 2 * w 1 := by simp [hc]
  have c1 : c 1 = v 2 * w 0 - v 0 * w 2 := by simp [hc]
  have c2 : c 2 = v 0 * w 1 - v 1 * w 0 := by simp [hc]
  have hcz : ∀ z : EuclideanSpace ℝ (Fin 3), inner ℝ z c = ((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2) := by
    intro z
    rw [inner3, c0, c1, c2]
    ring
  by_cases hsm : ‖c‖ < s
  · left
    have hv3 := unit3 hv
    have hw3 := unit3 hw
    have hn3 := unit3 h1
    rw [inner3] at h2
    have hcc : ‖c‖ ^ 2 = 1 - (v 0 * w 0 + v 1 * w 1 + v 2 * w 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner3, c0, c1, c2]
      linear_combination (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) * hv3 + hw3
    refine le_trans ?_ hsm.le
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hcc, inner3]
    set p := v 0 * w 0 + v 1 * w 1 + v 2 * w 2 with hp
    set q := w 0 * n0 0 + w 1 * n0 1 + w 2 * n0 2 with hq
    have e : 1 - p ^ 2 - q ^ 2 = (w 0 - p * v 0 - q * n0 0) ^ 2 + (w 1 - p * v 1 - q * n0 1) ^ 2
        + (w 2 - p * v 2 - q * n0 2) ^ 2 := by
      have : (w 0 - p * v 0 - q * n0 0) ^ 2 + (w 1 - p * v 1 - q * n0 1) ^ 2
        + (w 2 - p * v 2 - q * n0 2) ^ 2 = (w 0 * w 0 + w 1 * w 1 + w 2 * w 2)
          + p ^ 2 * (v 0 * v 0 + v 1 * v 1 + v 2 * v 2)
          + q ^ 2 * (n0 0 * n0 0 + n0 1 * n0 1 + n0 2 * n0 2)
          - 2 * p * (v 0 * w 0 + v 1 * w 1 + v 2 * w 2)
          - 2 * q * (w 0 * n0 0 + w 1 * n0 1 + w 2 * n0 2)
          + 2 * p * q * (n0 0 * v 0 + n0 1 * v 1 + n0 2 * v 2) := by ring
      rw [this, h2, hv3, hw3, hn3, ← hp, ← hq]
      ring
    have h0 : 0 ≤ 1 - p ^ 2 - q ^ 2 := by rw [e]; positivity
    linarith
  · right
    push Not at hsm
    have hc0 : 0 < ‖c‖ := hs.trans_le hsm
    refine ⟨‖c‖⁻¹ • c, ?_, fun z hz => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hc0.ne']
    · rw [real_inner_smul_right, hcz, abs_mul, abs_of_pos (inv_pos.mpr hc0), inv_mul_le_iff₀ hc0]
      nlinarith

open Classical in
/-- If fewer than half of the triples of `P` are transversal, a quarter of `P` is near a plane. -/
theorem plane_exists (P : Finset (EuclideanSpace ℝ (Fin 3))) (hP : ∀ v ∈ P, ‖v‖ = 1) (hne : P.Nonempty) {s : ℝ}
    (hs : 0 < s)
    (hT : (((P ×ˢ P ×ˢ P).filter fun p => s ^ 2 ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card : ℝ) <
      (P.card : ℝ) ^ 3 / 2) :
    ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧ (P.card : ℝ) ≤ 4 * ((P.filter fun v => |inner ℝ v n| ≤ s).card : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hn : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
  have hrow : ∀ v ∈ P, ∑ w ∈ P, ((P.filter fun z => |((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2)| < s ^ 2).card : ℝ) ≤
      (P.card : ℝ) ^ 2 / 2 := by
    intro v hv
    obtain ⟨n0, h0, H⟩ := plane_pair v (hP v hv) hs
    have h1 : ∀ w ∈ P, ((P.filter fun z => |((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2)| < s ^ 2).card : ℝ) ≤
        (if |inner ℝ w n0| ≤ s then (P.card : ℝ) else 0) + (P.card : ℝ) / 4 := by
      intro w hw
      by_cases hw0 : |inner ℝ w n0| ≤ s
      · rw [if_pos hw0]
        have : ((P.filter fun z => |((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2)| < s ^ 2).card : ℝ) ≤ P.card := by
          exact_mod_cast Finset.card_filter_le _ _
        linarith
      · rw [if_neg hw0]
        obtain ⟨n, hn1, hn2⟩ := (H w (hP w hw)).resolve_left hw0
        have h3 : ((P.filter fun z => |((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2)| < s ^ 2).card : ℝ) ≤
            (P.filter fun z => |inner ℝ z n| ≤ s).card := by
          exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ fun z _ hz => hn2 z hz)
        linarith [hcon n hn1]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    nlinarith [hcon n0 h0]
  have hsum : (((P ×ˢ P ×ˢ P).filter fun p => ¬ s ^ 2 ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card : ℝ) ≤
      (P.card : ℝ) ^ 3 / 2 := by
    have e : (((P ×ˢ P ×ˢ P).filter fun p => ¬ s ^ 2 ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card : ℝ) =
        ∑ v ∈ P, ∑ w ∈ P, ((P.filter fun z => |((v 1 * w 2 - v 2 * w 1) * z 0
            + (v 2 * w 0 - v 0 * w 2) * z 1
            + (v 0 * w 1 - v 1 * w 0) * z 2)| < s ^ 2).card : ℝ) := by
      rw [Finset.card_filter, Finset.sum_product]
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.card_filter]
      push_cast
      simp only [not_le]
    rw [e]
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have htot : (((P ×ˢ P ×ˢ P).filter fun p => s ^ 2 ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card : ℝ) +
      (((P ×ˢ P ×ˢ P).filter fun p => ¬ s ^ 2 ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card : ℝ) =
      (P.card : ℝ) ^ 3 := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_product,
      Finset.card_product]
    push_cast
    ring
  linarith

open Classical in
/-- Removal of thin cells: the loss is at most (number of cells) times (threshold), per scale. -/
theorem peel_cells {α β : Type*} [DecidableEq β] (S : Finset ℕ) (N : ℕ → α → α → Prop) (c : ℕ → α → β)
    (hc : ∀ i ∈ S, ∀ x y, c i x = c i y → N i x y) (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (W : Finset α) :
    ∃ C ⊆ W, (∀ i ∈ S, ∀ v ∈ C, t i ≤ ((C.filter (N i v)).card : ℝ)) ∧
      (W.card : ℝ) ≤ C.card + ∑ i ∈ S, ((W.image (c i)).card : ℝ) * t i := by
  induction W using Finset.strongInduction with
  | H W ih =>
    by_cases hst : ∀ i ∈ S, ∀ v ∈ W, t i ≤ ((W.filter (N i v)).card : ℝ)
    · refine ⟨W, subset_rfl, hst, ?_⟩
      have : 0 ≤ ∑ i ∈ S, ((W.image (c i)).card : ℝ) * t i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (ht i)
      linarith
    · push Not at hst
      obtain ⟨i, hi, v, hv, hlt⟩ := hst
      have hsub : W.filter (fun w => ¬ c i v = c i w) ⊂ W := by
        refine Finset.filter_ssubset.mpr ⟨v, hv, ?_⟩
        simp
      obtain ⟨C, hCW, hCs, hCc⟩ := ih _ hsub
      refine ⟨C, hCW.trans hsub.subset, hCs, ?_⟩
      have h1 : ((W.filter fun w => c i v = c i w).card : ℝ) ≤ t i := by
        refine le_trans ?_ hlt.le
        exact_mod_cast Finset.card_le_card
          (Finset.monotone_filter_right _ fun w _ hw => hc i hi v w hw)
      have h2 : ((W.filter fun w => c i v = c i w).card : ℝ) +
          ((W.filter fun w => ¬ c i v = c i w).card : ℝ) = W.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := W) (fun w => c i v = c i w)
      have h3 : ∑ k ∈ S, (((W.filter fun w => ¬ c i v = c i w).image (c k)).card : ℝ) * t k + t i ≤
          ∑ k ∈ S, ((W.image (c k)).card : ℝ) * t k := by
        rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
        have h4 : (((W.filter fun w => ¬ c i v = c i w).image (c i)).card : ℝ) + 1 ≤
            ((W.image (c i)).card : ℝ) := by
          have : ((W.filter fun w => ¬ c i v = c i w).image (c i)).card < (W.image (c i)).card := by
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.image_subset_image (Finset.filter_subset _ _), fun h => ?_⟩)
            have hm : c i v ∈ W.image (c i) := Finset.mem_image_of_mem _ hv
            rw [← h] at hm
            obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hm
            exact (Finset.mem_filter.mp hw).2 hwe.symm
          exact_mod_cast this
        have h5 : ∑ k ∈ S.erase i, (((W.filter fun w => ¬ c i v = c i w).image (c k)).card : ℝ) * t k
            ≤ ∑ k ∈ S.erase i, ((W.image (c k)).card : ℝ) * t k := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (ht k)
          exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
        nlinarith [mul_le_mul_of_nonneg_right h4 (ht i)]
      linarith

/-- Cell of a tube at mesh `r / 2`. -/
theorem cl_ex : ∃ f : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) → ℝ → EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℤ) × (Fin 3 → ℤ), ∀ a r v,
    f a r v = (fun i => ⌊v i / (r / 2)⌋, fun i => ⌊a v i / (r / 2)⌋) := ⟨_, fun _ _ _ => rfl⟩

theorem cl_eq (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    Classical.choose cl_ex a r v = (fun i => ⌊v i / (r / 2)⌋, fun i => ⌊a v i / (r / 2)⌋) :=
  Classical.choose_spec cl_ex a r v

theorem near_of_floor {x y : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ⌊x i / (r / 2)⌋ = ⌊y i / (r / 2)⌋) : ‖y - x‖ ≤ r := by
  have hi : ∀ i, (y i - x i) ^ 2 ≤ (r / 2) ^ 2 := by
    intro i
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (h i)
    rw [← sub_div, abs_div, abs_of_pos (half_pos hr), div_lt_one (half_pos hr), abs_sub_comm] at h1
    exact sq_le_sq' (by linarith [(abs_lt.mp h1).1]) (abs_lt.mp h1).2.le
  refine le_of_sq_le_sq ?_ hr.le
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply]
  nlinarith [hi 0, hi 1, hi 2]

theorem floor_near {x y : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r) (h : ‖y - x‖ ≤ r) (i : Fin 3) :
    ⌊x i / (r / 2)⌋ ∈ Finset.Icc (⌊y i / (r / 2)⌋ - 2) (⌊y i / (r / 2)⌋ + 2) := by
  have h1 : |y i - x i| ≤ r := by
    have := PiLp.norm_apply_le (y - x) i
    rw [PiLp.sub_apply, Real.norm_eq_abs] at this
    exact this.trans h
  have h2 : |y i / (r / 2) - x i / (r / 2)| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos (half_pos hr), div_le_iff₀ (half_pos hr)]
    linarith
  rw [abs_le] at h2
  rw [Finset.mem_Icc]
  constructor
  · rw [Int.le_floor]
    push_cast
    linarith [Int.floor_le (y i / (r / 2))]
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    linarith [Int.lt_floor_add_one (y i / (r / 2))]

open Classical in
/-- Stickiness bounds the number of cells. -/
theorem cells_le (V : Finset (EuclideanSpace ℝ (Fin 3))) (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {r s : ℝ} (hr : 0 < r)
    (h : ∀ v ∈ V, s ≤ ((V.filter fun w => ‖w - v‖ ≤ r ∧ ‖a w - a v‖ ≤ r).card : ℝ)) :
    ((V.image (Classical.choose cl_ex a r)).card : ℝ) * s ≤ 15625 * V.card := by
  let B : EuclideanSpace ℝ (Fin 3) → Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) := fun w =>
    (Fintype.piFinset fun i => Finset.Icc (⌊w i / (r / 2)⌋ - 2) (⌊w i / (r / 2)⌋ + 2)) ×ˢ
    (Fintype.piFinset fun i => Finset.Icc (⌊a w i / (r / 2)⌋ - 2) (⌊a w i / (r / 2)⌋ + 2))
  have hB : ∀ w, (B w).card = 15625 := by
    intro w
    have e : ∀ z : ℤ, (Finset.Icc (z - 2) (z + 2)).card = 5 := by
      intro z
      rw [Int.card_Icc]
      omega
    simp only [B, Finset.card_product, Fintype.card_piFinset, e]
    simp
  have h1 : ∀ k ∈ V.image (Classical.choose cl_ex a r), s ≤ ((V.filter fun w => k ∈ B w).card : ℝ) := by
    intro k hk
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    refine (h v hv).trans ?_
    refine Nat.cast_le.mpr (Finset.card_le_card (Finset.monotone_filter_right _ fun w _ hw => ?_))
    rw [cl_eq]
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
      Fintype.mem_piFinset.mpr fun i => ?_⟩
    · exact floor_near hr hw.1 i
    · exact floor_near hr hw.2 i
  calc ((V.image (Classical.choose cl_ex a r)).card : ℝ) * s = ∑ _k ∈ V.image (Classical.choose cl_ex a r), s := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ V.image (Classical.choose cl_ex a r), ((V.filter fun w => k ∈ B w).card : ℝ) := Finset.sum_le_sum h1
    _ = ∑ w ∈ V, (((V.image (Classical.choose cl_ex a r)).filter fun k => k ∈ B w).card : ℝ) := by
        exact_mod_cast Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := V.image (Classical.choose cl_ex a r)) (t := V) (fun k w => k ∈ B w)
    _ ≤ ∑ _w ∈ V, (15625 : ℝ) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have : ((V.image (Classical.choose cl_ex a r)).filter fun k => k ∈ B w).card ≤ (B w).card :=
          Finset.card_le_card fun k hk => (Finset.mem_filter.mp hk).2
        rw [hB] at this
        exact_mod_cast this
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Small powers. -/
theorem small_pow {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → δ ^ c * K ≤ 1 := by
  refine ⟨(1 / K) ^ (1 / c), by positivity, fun δ hδ hlt => ?_⟩
  have h1 : δ ^ c ≤ ((1 / K) ^ (1 / c)) ^ c := Real.rpow_le_rpow hδ.le hlt.le hc.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one] at h1
  rwa [le_div_iff₀ hK] at h1

/-- Interpolation: `M` is the mass, `B` the bound of the trilinear integral. -/
theorem interp {ι : Type*} (S : Finset ι) (m k : ι → ℝ) (hm : ∀ i ∈ S, 0 ≤ m i)
    (hk : ∀ i ∈ S, 0 ≤ k i) {M U B : ℝ} (hM : 0 < M) (hB0 : 0 < B)
    (hMk : M / 2 ≤ ∑ i ∈ S, m i * k i) (hU : ∑ i ∈ S, m i ≤ U)
    (hB : ∑ i ∈ S, m i * √(k i ^ 3 / 2) ≤ B) : M ^ 3 ≤ 256 * B ^ 2 * U := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 8 * B / M := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have h1 : ∀ i ∈ S, m i * k i ≤ l ^ 2 * m i + 2 / l * (m i * √(k i ^ 3 / 2)) := by
    intro i hi
    have hk0 := hk i hi
    have hsq := Real.sq_sqrt hk0
    have hs0 := Real.sqrt_nonneg (k i)
    set q := √(k i)
    have h2 : q ^ 3 / 2 ≤ √(k i ^ 3 / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← hsq]
      have : 0 ≤ q ^ 6 := by positivity
      nlinarith
    have h3 : k i ≤ l ^ 2 + 2 / l * (q ^ 3 / 2) := by
      have e : 2 / l * (q ^ 3 / 2) = q ^ 3 / l := by field_simp
      rw [e, ← hsq]
      rcases le_total q l with h | h
      · have : 0 ≤ q ^ 3 / l := by positivity
        nlinarith
      · have : q ^ 2 ≤ q ^ 3 / l := by
          rw [le_div_iff₀ hl0]
          nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg q)]
        nlinarith [sq_nonneg l]
    have h4 : 2 / l * (q ^ 3 / 2) ≤ 2 / l * √(k i ^ 3 / 2) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans (add_le_add_right h4 _)) (hm i hi)]
  have h2 := hMk.trans (Finset.sum_le_sum h1)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
  have h3 : 2 / l * ∑ i ∈ S, m i * √(k i ^ 3 / 2) ≤ 2 / l * B := by gcongr
  have h4 : 2 / l * B = M / 4 := by rw [hl]; field_simp; norm_num
  have h5 : l ^ 2 * ∑ i ∈ S, m i ≤ l ^ 2 * U := by gcongr
  have h6 : M / 4 ≤ l ^ 2 * U := by linarith
  rw [hl, div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h6
  nlinarith

theorem pat_fin {V : Finset (EuclideanSpace ℝ (Fin 3))} {Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))} (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤)
    {P : Finset (EuclideanSpace ℝ (Fin 3))} (hP : P.Nonempty) : volume {x | Classical.choose pat_ex V Y x = P} ≠ ⊤ := by
  obtain ⟨v, hv⟩ := hP
  by_cases hvV : v ∈ V
  · refine measure_ne_top_of_subset ?_ (hf v hvV)
    intro x hx
    have hx' : Classical.choose pat_ex V Y x = P := hx
    rw [← hx'] at hv
    exact (mem_pat.mp hv).2
  · have : {x | Classical.choose pat_ex V Y x = P} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => hvV ?_
      have hx' : Classical.choose pat_ex V Y x = P := hx
      rw [← hx'] at hv
      exact (mem_pat.mp hv).1
    rw [this, measure_empty]
    exact ENNReal.zero_ne_top

open Classical in
/-- The trilinear integral bound, read on the patterns with many transversal triples. -/
theorem tri_sum (V : Finset (EuclideanSpace ℝ (Fin 3))) (T Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (hYT : ∀ v ∈ V, Y v ⊆ T v)
    (S : Finset (Finset (EuclideanSpace ℝ (Fin 3)))) (hS : ∀ P ∈ S, P.Nonempty) {h B : ℝ} (hB0 : 0 ≤ B)
    (hT : ∀ P ∈ S, (P.card : ℝ) ^ 3 / 2 ≤
      ((P ×ˢ P ×ˢ P).filter fun p => h ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card)
    (hB : ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (√({p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) | (p.1 ∈ V ∧ x ∈ T p.1) ∧
        (p.2.1 ∈ V ∧ x ∈ T p.2.1) ∧ (p.2.2 ∈ V ∧ x ∈ T p.2.2) ∧
        h ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|}.ncard : ℝ)) ≤ ENNReal.ofReal B) :
    ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} * √((P.card : ℝ) ^ 3 / 2) ≤ B := by
  have hmP : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), MeasurableSet {x | Classical.choose pat_ex V Y x = P} := fun P =>
    meas_pat Y V hm fun Q => Q = P
  have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin 3), ∑ P ∈ S, ({x | Classical.choose pat_ex V Y x = P} : Set (EuclideanSpace ℝ (Fin 3))).indicator
      (fun _ => ENNReal.ofReal (√((P.card : ℝ) ^ 3 / 2))) x ≤ ENNReal.ofReal B := by
    refine (lintegral_mono fun x => ?_).trans hB
    have e : ∑ P ∈ S, ({x | Classical.choose pat_ex V Y x = P} : Set (EuclideanSpace ℝ (Fin 3))).indicator
        (fun _ => ENNReal.ofReal (√((P.card : ℝ) ^ 3 / 2))) x =
        if Classical.choose pat_ex V Y x ∈ S then ENNReal.ofReal (√(((Classical.choose pat_ex V Y x).card : ℝ) ^ 3 / 2)) else 0 := by
      rw [← Finset.sum_ite_eq S (Classical.choose pat_ex V Y x) fun P => ENNReal.ofReal (√((P.card : ℝ) ^ 3 / 2))]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Set.indicator_apply]
      rfl
    rw [e]
    split_ifs with hx
    · refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ((hT _ hx).trans ?_))
      rw [← Set.ncard_coe_finset]
      refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ ?_)
      · intro p hp
        have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
        obtain ⟨g1, g2⟩ := Finset.mem_product.mp hp'.1
        obtain ⟨g2, g3⟩ := Finset.mem_product.mp g2
        have g1 := mem_pat.mp g1
        have g2 := mem_pat.mp g2
        have g3 := mem_pat.mp g3
        exact ⟨⟨g1.1, hYT _ g1.1 g1.2⟩, ⟨g2.1, hYT _ g2.1 g2.2⟩, ⟨g3.1, hYT _ g3.1 g3.2⟩, hp'.2⟩
      · refine (V ×ˢ V ×ˢ V).finite_toSet.subset fun p hp => ?_
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨hp.1.1, Finset.mem_product.mpr ⟨hp.2.1.1, hp.2.2.1.1⟩⟩)
    · exact zero_le
  rw [lintegral_finsetSum S fun P _ => measurable_const.indicator (hmP P)] at h1
  have h2 : ∑ P ∈ S, ∫⁻ x : EuclideanSpace ℝ (Fin 3), ({x | Classical.choose pat_ex V Y x = P} : Set (EuclideanSpace ℝ (Fin 3))).indicator
      (fun _ => ENNReal.ofReal (√((P.card : ℝ) ^ 3 / 2))) x =
      ENNReal.ofReal (∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} * √((P.card : ℝ) ^ 3 / 2)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun P _ => by positivity]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [lintegral_indicator_const (hmP P), ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal (pat_fin hf (hS P hP)), mul_comm]
  rw [h2] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h1

open Classical in
/-- Mass of the shadings cut by a pattern-dependent condition. -/
theorem cut_mass (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset (EuclideanSpace ℝ (Fin 3)))) (hS : ∀ P ∈ S, P.Nonempty)
    (hSV : ∀ P ∈ S, P ⊆ V) (G : EuclideanSpace ℝ (Fin 3) → Finset (EuclideanSpace ℝ (Fin 3)) → Prop) :
    ∑ v ∈ V, volume.real (Y v ∩ {x | Classical.choose pat_ex V Y x ∈ S.filter fun P => G v P}) =
      ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} * ((P.filter fun v => G v P).card : ℝ) := by
  rw [Finset.sum_congr rfl fun v hv => y_eq Y V hm hf (S.filter fun P => G v P)
    (fun P hP => hS P (Finset.mem_filter.mp hP).1) v hv]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP => ?_
  have e : ∀ v ∈ V, (if G v P then (if v ∈ P then volume.real {x | Classical.choose pat_ex V Y x = P} else 0) else 0) =
      if v ∈ P.filter (fun v => G v P) then volume.real {x | Classical.choose pat_ex V Y x = P} else 0 := by
    intro v _
    by_cases h1 : G v P <;> by_cases h2 : v ∈ P <;> simp [h1, h2]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm,
    Finset.inter_eq_right.mpr ((Finset.filter_subset _ _).trans (hSV P hP))]

open Classical in
/-- A large subfamily of a very sticky family contains a large, slightly less sticky subfamily. -/
theorem resticky {δ ζ η : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : η ≤ ζ / 4)
    (hlog : δ ^ (ζ / 4) * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1)
    (hsm : δ ^ (ζ / 4) * 10 ^ 8 ≤ 1) (V W : Finset (EuclideanSpace ℝ (Fin 3))) (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (hWV : W ⊆ V)
    (hV : ∀ v ∈ V, ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j → δ ^ (ζ / 4) * ((1 / 2) ^ j / δ) ^ 2 ≤
      ((V.filter fun w => ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j).card : ℝ))
    (hW : δ ^ η * V.card ≤ 1280 * W.card) :
    ∃ C ⊆ W, (∀ v ∈ C, ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j → δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2 ≤
      ((C.filter fun w => ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j).card : ℝ)) ∧
      δ ^ η * V.card ≤ 2560 * C.card := by
  have hinv : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hlog0 : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg (by norm_num) hinv
  let J : ℕ := ⌊Real.logb 2 (1 / δ)⌋₊
  let S : Finset ℕ := (Finset.range (J + 1)).filter fun j => δ ≤ (1 / 2 : ℝ) ^ j
  have hSmem : ∀ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j → j ∈ S := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hj⟩
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast,
      le_div_iff₀ hδ]
    calc (2 : ℝ) ^ j * δ ≤ 2 ^ j * (1 / 2) ^ j := by gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  have hScard : (S.card : ℝ) ≤ Real.logb 2 (1 / δ) + 1 := by
    have h5 : (S.card : ℝ) ≤ (J : ℝ) + 1 := by
      have := Finset.card_filter_le (Finset.range (J + 1)) fun j => δ ≤ (1 / 2 : ℝ) ^ j
      rw [Finset.card_range] at this
      exact_mod_cast this
    have h6 : (J : ℝ) ≤ Real.logb 2 (1 / δ) := Nat.floor_le hlog0
    linarith
  obtain ⟨C, hCW, hCs, hCc⟩ := peel_cells S
    (fun j v w => ‖w - v‖ ≤ (1 / 2 : ℝ) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2 : ℝ) ^ j)
    (fun j => Classical.choose cl_ex a ((1 / 2 : ℝ) ^ j))
    (fun j _ x y hxy => by
      simp only [cl_eq] at hxy
      have h1 := congrArg Prod.fst hxy
      have h2 := congrArg Prod.snd hxy
      exact ⟨near_of_floor (by positivity) fun i => congrFun h1 i,
        near_of_floor (by positivity) fun i => congrFun h2 i⟩)
    (fun j => δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) (fun j => by positivity) W
  refine ⟨C, hCW, fun v hv j hj => by convert hCs j (hSmem j hj) v hv, ?_⟩
  set p := δ ^ (ζ / 4) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hδ _
  have hpz : δ ^ ζ = p * (p * p * p) := by
    rw [hp, ← Real.rpow_add hδ, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    congr 1
    ring
  have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  have hterm : ∀ j ∈ S, ((W.image (Classical.choose cl_ex a ((1 / 2 : ℝ) ^ j))).card : ℝ) *
      (δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) ≤ 15625 * V.card * (p * p * p) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have h1 := cells_le V a (r := (1 / 2 : ℝ) ^ j) (by positivity) fun v hv => hV v hv j hj'
    have h2 : ((W.image (Classical.choose cl_ex a ((1 / 2 : ℝ) ^ j))).card : ℝ) ≤
        ((V.image (Classical.choose cl_ex a ((1 / 2 : ℝ) ^ j))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.image_subset_image hWV)
    calc _ ≤ ((V.image (Classical.choose cl_ex a ((1 / 2 : ℝ) ^ j))).card : ℝ) *
          (δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) := by gcongr
      _ = ((V.image (Classical.choose cl_ex a ((1 / 2 : ℝ) ^ j))).card : ℝ) * (p * ((1 / 2) ^ j / δ) ^ 2)
          * (p * p * p) := by rw [hpz]; ring
      _ ≤ _ := by gcongr
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hpη : p ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hη
  have hSp : p * S.card ≤ 1 := by
    have : p * S.card ≤ p * (4 * (Real.logb 2 (1 / δ) + 1)) := by
      gcongr
      linarith
    linarith
  have hfin : (S.card : ℝ) * (15625 * V.card * (p * p * p)) ≤ δ ^ η * V.card / 2560 := by
    have e : (S.card : ℝ) * (15625 * V.card * (p * p * p)) =
        (p * S.card) * ((p * 10 ^ 8) * (p * V.card)) * (15625 / 10 ^ 8) := by ring
    have h3 : (p * 10 ^ 8) * (p * V.card) ≤ 1 * (δ ^ η * V.card) := by gcongr
    have h4 : (p * S.card) * ((p * 10 ^ 8) * (p * V.card)) ≤ 1 * (1 * (δ ^ η * V.card)) := by
      gcongr
    have h5 : 0 ≤ δ ^ η * V.card := by positivity
    rw [e]
    linarith
  have hCc' : (W.card : ℝ) ≤ C.card + δ ^ η * V.card / 2560 :=
    hCc.trans (add_le_add_right (hsum.trans hfin) _)
  linarith

theorem fin_arithB {p q r e N C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (he : e ≤ p * r * q) (hr : r * N ≤ 2560 * C) (h : q * 6400 ≤ 1) : e * N ≤ p * C := by
  have h1 : e * N ≤ p * r * q * N := mul_le_mul_of_nonneg_right he hN
  have h2 : p * q * (r * N) ≤ p * q * (2560 * C) := mul_le_mul_of_nonneg_left hr (by positivity)
  have h3 : p * C * (q * 6400) ≤ p * C * 1 := mul_le_mul_of_nonneg_left h (by positivity)
  have h4 : 0 ≤ p * C := by positivity
  nlinarith

theorem fin_arithA {δ ε η q M U : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hη : η ≤ ε / 16)
    (hq : 0 < q) (hq1 : q ≤ 25) (hM : δ ^ η * q ≤ M)
    (h5 : δ ^ (ε / 4) * 6400 ≤ 1)
    (h : M ^ 3 ≤ 256 * (δ ^ (-(ε / 8)) * √(q ^ 3)) ^ 2 * U) : δ ^ ε * q ≤ U := by
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hF : 0 < δ ^ (ε / 8) := Real.rpow_pos_of_pos hδ _
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.rpow_neg hδ.le] at h
  have h1 : (δ ^ η * q) ^ 3 ≤ M ^ 3 := by gcongr
  have h2 : (δ ^ η) ^ 3 * (δ ^ (ε / 8)) ^ 2 ≤ 256 * U := by
    have h3 := h1.trans h
    have h4 : (δ ^ η) ^ 3 * q ^ 3 ≤ (256 * ((δ ^ (ε / 8))⁻¹) ^ 2 * U) * q ^ 3 := by
      calc _ = (δ ^ η * q) ^ 3 := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_right h4 (by positivity)
    calc _ ≤ (256 * ((δ ^ (ε / 8))⁻¹) ^ 2 * U) * (δ ^ (ε / 8)) ^ 2 := by gcongr
      _ = _ := by field_simp
  have h7 : δ ^ ε ≤ (δ ^ η) ^ 3 * (δ ^ (ε / 8)) ^ 2 * δ ^ (ε / 4) := by
    rw [← Real.rpow_natCast (δ ^ η), ← Real.rpow_natCast (δ ^ (ε / 8)), ← Real.rpow_mul hδ.le,
      ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ, ← Real.rpow_add hδ]
    refine Real.rpow_le_rpow_of_exponent_ge hδ hδ1 ?_
    push_cast
    linarith
  have hG : 0 < δ ^ (ε / 4) := Real.rpow_pos_of_pos hδ _
  have hU : 0 ≤ U := by
    have : 0 < (δ ^ η) ^ 3 * (δ ^ (ε / 8)) ^ 2 := by positivity
    linarith
  have h8 : δ ^ ε ≤ 256 * U * δ ^ (ε / 4) := h7.trans (by gcongr)
  calc δ ^ ε * q ≤ (256 * U * δ ^ (ε / 4)) * 25 := by gcongr
    _ = U * (δ ^ (ε / 4) * 6400) := by ring
    _ ≤ U * 1 := by gcongr
    _ = U := mul_one U

set_option maxHeartbeats 1000000 in
open Classical in
/-- The reduction. -/
theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 ε hε hε2
  obtain ⟨κ, hκ, d₁, hd₁, G1⟩ := h1 (ε / 8) (by linarith)
  obtain ⟨ζ, hζ, η₂, hη₂, d₂, hd₂, G2⟩ := h2 (ε / 2) (by linarith) (by linarith) (κ / 2)
    (by linarith)
  obtain ⟨d₃, hd₃, hd₃1, G3⟩ := log_absorb (ζ / 4) (by linarith)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := ζ / 4) (K := 10 ^ 8) (by linarith) (by norm_num)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := ε / 4) (K := 6400) (by linarith) (by norm_num)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := η₂ / 2) (K := 16) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₂ / 2) (min (ζ / 4) (ε / 16)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hηa : η ≤ η₂ / 2 := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ ζ / 4 := by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηc : η ≤ ε / 16 := by rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
  clear hη
  refine ⟨ζ / 4, by linarith, η, hη0, min (min d₁ d₂) (min (min d₃ d₄) (min d₅ d₆)),
    lt_min (lt_min hd₁ hd₂) (lt_min (lt_min hd₃ hd₄) (lt_min hd₅ hd₆)), ?_⟩
  intro δ hδ hlt u V a Y hu hV hsep ha hY hst
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl1, hl2⟩, ⟨hl3, hl4⟩, hl5, hl6⟩ := hlt
  have hδ1 : δ ≤ 1 := (hl3.trans_le hd₃1).le
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  have hN : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  have hYv : ∀ v ∈ V, volume (Y v) ≤ ENNReal.ofReal (80 * δ ^ 2) := fun v hv =>
    (measure_mono (hY v hv).2.1).trans (tube_vol (a v) v (hV v hv).1 hδ hδ1)
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    ((hYv v hv).trans_lt ENNReal.ofReal_lt_top).ne
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hUf : volume (⋃ v ∈ V, Y v) ≠ ⊤ :=
    ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  let S0 : Finset (Finset (EuclideanSpace ℝ (Fin 3))) := V.powerset.filter fun P => P.Nonempty
  have hS0 : ∀ P ∈ S0, P.Nonempty := fun P hP => (Finset.mem_filter.mp hP).2
  have hS0V : ∀ P ∈ S0, P ⊆ V := fun P hP =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  let m : Finset (EuclideanSpace ℝ (Fin 3)) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  have hmass : δ ^ η * (δ ^ 2 * V.card) ≤ ∑ P ∈ S0, m P * P.card := by
    have e := cut_mass V Y hm hf S0 hS0 hS0V fun _ _ => True
    simp only [Finset.filter_true] at e
    rw [← e]
    have : ∀ v ∈ V, δ ^ η * δ ^ 2 ≤ volume.real (Y v ∩ {x | Classical.choose pat_ex V Y x ∈ S0}) := by
      intro v hv
      have e2 : Y v ∩ {x | Classical.choose pat_ex V Y x ∈ S0} = Y v := by
        refine Set.inter_eq_left.mpr fun x hx => ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw => (mem_pat.mp hw).1,
          ⟨v, mem_pat.mpr ⟨hv, hx⟩⟩⟩
      rw [e2]
      exact (ENNReal.ofReal_le_iff_le_toReal (hf v hv)).mp (hY v hv).2.2
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum this)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have hMpos : 0 < ∑ P ∈ S0, m P * P.card := lt_of_lt_of_le (by positivity) hmass
  have hssq : (δ ^ (κ / 2)) ^ 2 = δ ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1
    push_cast
    ring
  let T : Finset (EuclideanSpace ℝ (Fin 3)) → Prop := fun P => (P.card : ℝ) ^ 3 / 2 ≤
    ((P ×ˢ P ×ˢ P).filter fun p => δ ^ κ ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card
  have hsplit : ∑ P ∈ S0.filter T, m P * P.card + ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card =
      ∑ P ∈ S0, m P * P.card := Finset.sum_filter_add_sum_filter_not _ _ _
  by_cases hA : (∑ P ∈ S0, m P * P.card) / 2 ≤ ∑ P ∈ S0.filter T, m P * P.card
  · -- transversal case
    have hSA : ∀ P ∈ S0.filter T, P.Nonempty := fun P hP => hS0 P (Finset.mem_filter.mp hP).1
    have hB0 : 0 < δ ^ (-(ε / 8)) * √((δ ^ 2 * (V.card : ℝ)) ^ 3) := by positivity
    have k1 := tri_sum V (fun v => thickening δ (affineSegment ℝ (a v) (a v + v))) Y hm hf
      (fun v hv => (hY v hv).2.1) (S0.filter T) hSA hB0.le
      (fun P hP => (Finset.mem_filter.mp hP).2) (G1 δ hδ hl1 u V a hu hV hsep ha)
    have k2 : ∑ P ∈ S0.filter T, m P ≤ volume.real (⋃ v ∈ V, Y v) := by
      rw [← fam_vol Y V hm hf _ hSA]
      refine measureReal_mono (fun x hx => ?_) hUf
      obtain ⟨v, hv⟩ := hSA _ hx
      exact Set.mem_iUnion₂.mpr ⟨v, (mem_pat.mp hv).1, (mem_pat.mp hv).2⟩
    have k3 := interp (S0.filter T) m (fun P => (P.card : ℝ)) (fun P _ => hm0 P)
      (fun P _ => Nat.cast_nonneg _) hMpos hB0 hA k2 k1
    have hq1 : δ ^ 2 * (V.card : ℝ) ≤ 25 := by
      have c1 := count u V hu hδ hV hsep u 1 hδ1
      have c2 : V.filter (fun w => ‖u - w‖ < 1) = V := by
        refine Finset.filter_true_of_mem fun w hw => ?_
        have := (hV w hw).2
        rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at this
        linarith
      rw [c2, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)] at c1
      linarith
    have k4 := fin_arithA hδ hδ1 hε hηc (by positivity) hq1 hmass (G5 δ hδ hl5) k3
    refine (ENNReal.ofReal_le_iff_le_toReal hUf).mpr (le_trans (le_of_eq ?_) k4)
    ring
  · -- plany case
    push Not at hA
    have hs0 : 0 < δ ^ (κ / 2) := Real.rpow_pos_of_pos hδ _
    have hex : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧ (P ∈ S0.filter (fun P => ¬ T P) →
        (P.card : ℝ) ≤ 4 * ((P.filter fun v => |inner ℝ v n| ≤ δ ^ (κ / 2)).card : ℝ)) := by
      intro P
      by_cases hP : P ∈ S0.filter (fun P => ¬ T P)
      · obtain ⟨hP0, hPT⟩ := Finset.mem_filter.mp hP
        obtain ⟨n, hn, hn2⟩ := plane_exists P (fun v hv => (hV v (hS0V P hP0 hv)).1) (hS0 P hP0) hs0
          (by rw [hssq]; exact not_le.mp hPT)
        exact ⟨n, hn, fun _ => hn2⟩
      · exact ⟨u, hu, fun h => absurd h hP⟩
    choose g hg1 hg2 using hex
    set SB := S0.filter (fun P => ¬ T P) with hSB
    let Z : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) := fun v => Y v ∩
      {x | Classical.choose pat_ex V Y x ∈ SB.filter fun P => |inner ℝ v (g P)| ≤ δ ^ (κ / 2)}
    have hZY : ∀ v, Z v ⊆ Y v := fun v => Set.inter_subset_left
    have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZY v) (hf v hv)
    have hZm : ∀ v ∈ V, MeasurableSet (Z v) := fun v hv => (hm v hv).inter
      (meas_pat Y V hm fun Q => Q ∈ SB.filter fun P => |inner ℝ v (g P)| ≤ δ ^ (κ / 2))
    have hZmass : (∑ P ∈ S0, m P * P.card) / 8 ≤ ∑ v ∈ V, volume.real (Z v) := by
      rw [cut_mass V Y hm hf SB (fun P hP => hS0 P (Finset.mem_filter.mp hP).1)
        (fun P hP => hS0V P (Finset.mem_filter.mp hP).1) fun v P => |inner ℝ v (g P)| ≤ δ ^ (κ / 2)]
      have : ∑ P ∈ SB, m P * P.card ≤ 4 * ∑ P ∈ SB, m P *
          ((P.filter fun v => |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun P hP => ?_
        nlinarith [mul_le_mul_of_nonneg_left (hg2 P hP) (hm0 P)]
      linarith
    have hη2 : δ ^ η₂ * 16 ≤ δ ^ η := by
      have e : δ ^ η₂ = δ ^ (η₂ / 2) * δ ^ (η₂ / 2) := by rw [← Real.rpow_add hδ, add_halves]
      have h3 : δ ^ (η₂ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηa
      have h4 : 0 < δ ^ (η₂ / 2) := Real.rpow_pos_of_pos hδ _
      rw [e]
      nlinarith [G6 δ hδ hl6, mul_le_mul_of_nonneg_left (G6 δ hδ hl6) h4.le]
    let W : Finset (EuclideanSpace ℝ (Fin 3)) := V.filter fun v => δ ^ η₂ * δ ^ 2 ≤ volume.real (Z v)
    have hWV : W ⊆ V := Finset.filter_subset _ _
    have hWc : δ ^ η * V.card ≤ 1280 * W.card := by
      have h3 : ∑ v ∈ V, volume.real (Z v) ≤
          ∑ v ∈ V, ((if δ ^ η₂ * δ ^ 2 ≤ volume.real (Z v) then 80 * δ ^ 2 else 0)
            + δ ^ η₂ * δ ^ 2) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have h0 : 0 ≤ δ ^ η₂ * δ ^ 2 := by positivity
        split_ifs with h
        · have : volume.real (Z v) ≤ 80 * δ ^ 2 := by
            refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
            exact (measure_mono (hZY v)).trans (hYv v hv)
          linarith
        · linarith [not_le.mp h]
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at h3
      have h4 : (V.card : ℝ) * (δ ^ η₂ * δ ^ 2) * 16 ≤ V.card * (δ ^ η * δ ^ 2) := by
        have : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hη2 this]
      have h5 : (δ ^ η * V.card) * δ ^ 2 ≤ (1280 * W.card) * δ ^ 2 := by
        change _ ≤ (W.card : ℝ) * (80 * δ ^ 2) + _ at h3
        linarith
      exact le_of_mul_le_mul_right h5 (by positivity)
    have hnc : ∀ (W : Finset (EuclideanSpace ℝ (Fin 3))) (j : ℕ) (v : EuclideanSpace ℝ (Fin 3)),
        {w | w ∈ W ∧ ‖w - v‖ ≤ (1 / 2 : ℝ) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2 : ℝ) ^ j}.ncard =
          (W.filter fun w => ‖w - v‖ ≤ (1 / 2 : ℝ) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2 : ℝ) ^ j).card := by
      intro W j v
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
    obtain ⟨C, hCW, hCs, hCc⟩ := resticky hδ hδ1 hηb (G3 δ hδ hl3) (G4 δ hδ hl4) V W a hWV
      (fun v hv j hj => by rw [← hnc]; exact hst v hv j hj) hWc
    have hCV : C ⊆ V := hCW.trans hWV
    have key := G2 δ hδ hl2 u C a Z (fun x => g (Classical.choose pat_ex V Y x)) hu (fun v hv => hV v (hCV hv))
      (fun v hv w hw => hsep v (hCV hv) w (hCV hw)) (fun v hv => ha v (hCV hv))
      (fun v hv => ⟨hZm v (hCV hv), (hZY v).trans (hY v (hCV hv)).2.1,
        (ENNReal.ofReal_le_iff_le_toReal (hZf v (hCV hv))).mpr
          (Finset.mem_filter.mp (hCW hv)).2⟩)
      (fun v hv j hj => by rw [hnc]; exact hCs v hv j hj)
      (fun s _ => meas_pat Y V hm fun P => g P ∈ s) (fun x => hg1 _)
      (fun v hv x hx => (Finset.mem_filter.mp hx.2).2)
    have hsub : (⋃ v ∈ C, Z v) ⊆ ⋃ v ∈ V, Y v := by
      intro x hx
      obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨v, hCV hv, hZY v hxv⟩
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (key.trans (measure_mono hsub))
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h7 : δ ^ ε ≤ δ ^ (ε / 2) * δ ^ η * δ ^ (ε / 4) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    exact fin_arithB (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg hδ.le _) hN.le
      (Nat.cast_nonneg _) h7 hCc (G5 δ hδ hl5)

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
