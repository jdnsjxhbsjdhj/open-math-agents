import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Broad-plany versus transversal versus narrow split of the non-sticky Wang-Zahl self-improvement

Decomposes the post-Wolff non-sticky exponent self-improvement step (Wang-Zahl, arXiv:2502.17655)
into three geometric components according to the direction distribution of shaded tubes through each
point of the union:

- `H1`: Trilinear (transversal) Kakeya estimate in three dimensions with an arbitrarily small power
  loss (Bennett-Carbery-Tao; L. Guth, arXiv:1409.4683). Bounds the integral of the square root of
  the number of `δ ^ κ`-transversal tube triples through each point, independent of stickiness.
- `H2`: Extremal broad plany constant-multiplicity non-sticky self-improvement (the genuine open
  non-sticky grain/regulus core of Wang-Zahl, arXiv:2502.17655). Given the averaged tube-union
  estimate above critical exponent `ε ∈ (0, 1/2]` and non-stickiness with exponent `ζ > 0` at one
  dyadic scale, selects a broadness threshold `σ ∈ (0, 1]` and an improved exponent `ε₁ < ε` valid
  whenever shaded directions through each point lie within `δ ^ κ` of a measurable unit normal,
  satisfy `δ ^ (-(σ * θ)) * ρ ^ θ` cap broadness across all scales `δ ≤ ρ ≤ 1`, and have constant
  multiplicity up to a factor of `2`.
- `H3`: Unconditional narrow self-improvement at scale `δ ^ σ`: if the averaged estimate holds at
  exponent `ε`, then for families whose shaded directions through every point have diameter at most
  `2 * δ ^ σ`, every exponent above `(1 - σ) * ε` holds (by hyperplane basepoint alignment and
  anisotropic rescaling of `(δ ^ σ)`-fat-tubes).
- `main`: Converts the pointwise-shaded induction hypothesis above `ε` into averaged-mass form via
  Markov filtering (`avg_of_loc`), splits point patterns into broad versus narrow caps of radius at
  most `δ ^ (σ / 2)`, handles narrow points by `H3`, splits broad points into transversal triples
  (`H1` + interpolation) versus plany points (`plane_exists`), and dyadically pigeonholes point
  multiplicity (`regular`) to invoke `H2`.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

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
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      ∫⁻ x : EuclideanSpace ℝ (Fin 3), ENNReal.ofReal (Real.sqrt
        ({p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
          (p.1 ∈ V ∧ x ∈ thickening δ (affineSegment ℝ (a p.1) (a p.1 + p.1))) ∧
          (p.2.1 ∈ V ∧ x ∈ thickening δ (affineSegment ℝ (a p.2.1) (a p.2.1 + p.2.1))) ∧
          (p.2.2 ∈ V ∧ x ∈ thickening δ (affineSegment ℝ (a p.2.2) (a p.2.2 + p.2.2))) ∧
          δ ^ κ ≤ |(p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2|}.ncard : ℝ)) ≤
        ENNReal.ofReal (δ ^ (-ε) * Real.sqrt ((δ ^ 2 * (V.card : ℝ)) ^ 3))

/-- Extremal broad plany constant-multiplicity non-sticky self-improvement (Wang-Zahl core). -/
def H2 : Prop :=
  let Q (ε : ℝ) (b : ℝ → Finset (EuclideanSpace ℝ (Fin 3)) →
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      (EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) → Prop) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ u (V : Finset (EuclideanSpace ℝ (Fin 3))) a Y,
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      b δ V a Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Q ε' fun _ _ _ _ => True) →
  ∀ ζ : ℝ, 0 < ζ →
  ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < ε ∧ ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
    Q ε₁ fun δ V a Y =>
      (∃ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j ∧ ∀ v ∈ V,
        ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ) ≤
          δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) ∧
      (∃ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) ∧
      (∀ x w (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-(σ * θ)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧
      (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v,
        μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)

/-- Unconditional narrow self-improvement at scale `δ ^ σ` by rescaling: if the averaged estimate
holds with loss `δ ^ ε`, and shaded directions through each point have diameter at most `2 * δ ^ σ`,
then every loss exponent above `(1 - σ) * ε` holds. -/
def H3 : Prop :=
  let Q : ℝ → (ℝ → Finset (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) → Prop) → Prop := fun ε b =>
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧
        Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → (Q ε fun _ _ _ => True) → ∀ σ : ℝ, 0 < σ → σ < 1 →
  ∀ ε₁ : ℝ, (1 - σ) * ε < ε₁ →
    Q ε₁ fun δ V Y => ∀ x : EuclideanSpace ℝ (Fin 3), ∀ v ∈ V, ∀ w ∈ V, x ∈ Y v → x ∈ Y w → ‖v - w‖ ≤ 2 * δ ^ σ

theorem vol_ball_le (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) ≤ ENNReal.ofReal (5 * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 ≤ r ^ 3 := by positivity
  nlinarith [Real.pi_lt_d2, mul_le_mul_of_nonneg_left Real.pi_lt_d2.le h3]

theorem piece (a v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) {δ L t0 : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (S : Set (EuclideanSpace ℝ (Fin 3)))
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

theorem count (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3))) (hu : ‖u‖ = 1)
    {δ : ℝ} (hδ : 0 < δ)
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

theorem card_25 {u : EuclideanSpace ℝ (Fin 3)} {V : Finset (EuclideanSpace ℝ (Fin 3))} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hu : ‖u‖ = 1)
    (hV : ∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ))
    (hsep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) : δ ^ 2 * (V.card : ℝ) ≤ 25 := by
  classical
  have c1 := count u V hu hδ hV hsep u 1 hδ1
  have c2 : V.filter (fun w => ‖u - w‖ < 1) = V := by
    refine Finset.filter_true_of_mem fun w hw => ?_
    have := (hV w hw).2
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at this
    linarith
  rw [c2, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)] at c1
  linarith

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
      intro x; ext z; simp [mem_pat]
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

theorem fam_vol (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (V : Finset (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (S : Finset (Finset (EuclideanSpace ℝ (Fin 3)))) (hS : ∀ P ∈ S, P.Nonempty) :
    volume.real {x | Classical.choose pat_ex V Y x ∈ S} = ∑ P ∈ S, volume.real {x | Classical.choose pat_ex V Y x = P} := by
  have e : {x | Classical.choose pat_ex V Y x ∈ S} = ⋃ P ∈ S, {x | Classical.choose pat_ex V Y x = P} := by
    ext x; simp
  have h1 : Set.PairwiseDisjoint (↑S) fun P => {x | Classical.choose pat_ex V Y x = P} := by
    intro P _ P' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    exact (show Classical.choose pat_ex V Y x = P from hx).symm.trans hx'
  have h2 : ∀ P ∈ S, MeasurableSet {x | Classical.choose pat_ex V Y x = P} := fun P _ =>
    meas_pat Y V hm fun Q => Q = P
  have h3 : ∀ P ∈ S, volume {x | Classical.choose pat_ex V Y x = P} ≠ ⊤ := fun P hP =>
    pat_fin hf (hS P hP)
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
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_filter, mem_pat]
  tauto

open Classical in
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
theorem cut (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (G : EuclideanSpace ℝ (Fin 3) → Finset (EuclideanSpace ℝ (Fin 3)) → Prop) :
    ∃ Z : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) ∧ (∀ v ∈ V, MeasurableSet (Z v)) ∧
      (∀ v ∈ V, ∀ x, x ∈ Z v ↔ x ∈ Y v ∧ G v (Classical.choose pat_ex V Y x)) ∧
      ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ V.powerset.filter (fun P => P.Nonempty),
        volume.real {x | Classical.choose pat_ex V Y x = P} * ((P.filter fun v => G v P).card : ℝ) := by
  obtain ⟨S0, hd⟩ : ∃ S0 : Finset (Finset (EuclideanSpace ℝ (Fin 3))), S0 = V.powerset.filter (fun P => P.Nonempty) :=
    ⟨_, rfl⟩
  rw [← hd]
  have hS0 : ∀ P ∈ S0, P.Nonempty := fun P hP => by
    rw [hd] at hP; exact (Finset.mem_filter.mp hP).2
  have hS0V : ∀ P ∈ S0, P ⊆ V := fun P hP => by
    rw [hd] at hP; exact Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  have hin : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), P ⊆ V → P.Nonempty → P ∈ S0 := fun P h1 h2 => by
    rw [hd]; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩
  clear hd
  have hc := cut_mass V Y hm hf S0 hS0 hS0V G
  refine ⟨fun v => Y v ∩ {x | Classical.choose pat_ex V Y x ∈ S0.filter fun P => G v P}, fun v => Set.inter_subset_left,
    fun v hv => (hm v hv).inter (meas_pat Y V hm fun Q => Q ∈ S0.filter fun P => G v P), ?_, hc⟩
  intro v hv x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (Finset.mem_filter.mp h2).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Finset.mem_filter.mpr ⟨hin _ (fun w hw => (mem_pat.mp hw).1)
      ⟨v, mem_pat.mpr ⟨hv, h1⟩⟩, h2⟩⟩

open Classical in
theorem mass_pat (V : Finset (EuclideanSpace ℝ (Fin 3))) (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (hm : ∀ v ∈ V, MeasurableSet (Y v))
    (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) :
    ∑ v ∈ V, volume.real (Y v) = ∑ P ∈ V.powerset.filter (fun P => P.Nonempty),
        volume.real {x | Classical.choose pat_ex V Y x = P} * (P.card : ℝ) := by
  obtain ⟨Z, _, _, h3, h4⟩ := cut V Y hm hf fun _ _ => True
  simp only [Finset.filter_true] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun v hv => ?_
  congr 1
  ext x
  rw [h3 v hv x]
  simp

theorem inner3 (v w : EuclideanSpace ℝ (Fin 3)) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem unit3 {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
  rw [← inner3, real_inner_self_eq_norm_sq, hv, one_pow]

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
    intro z; rw [inner3, c0, c1, c2]; ring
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

theorem small_pow {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ < d → δ ^ c * K ≤ 1 := by
  refine ⟨(1 / K) ^ (1 / c), by positivity, fun δ hδ hlt => ?_⟩
  have h1 : δ ^ c ≤ ((1 / K) ^ (1 / c)) ^ c := Real.rpow_le_rpow hδ.le hlt.le hc.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one] at h1
  rwa [le_div_iff₀ hK] at h1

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

open Classical in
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

theorem bnd_mono {δ ε ε' n : ℝ} {m : ENNReal} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ε ≤ ε') (hn : 0 ≤ n)
    (H : ENNReal.ofReal (δ ^ ε * n * δ ^ 2) ≤ m) : ENNReal.ofReal (δ ^ ε' * n * δ ^ 2) ≤ m := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) H
  have := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 h
  gcongr

theorem mass_real {V : Finset (EuclideanSpace ℝ (Fin 3))} {Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))} (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) (x : ℝ) :
    ENNReal.ofReal x ≤ ∑ v ∈ V, volume (Y v) ↔ x ≤ ∑ v ∈ V, volume.real (Y v) := by
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.mpr hf), ENNReal.toReal_sum hf]
  rfl

theorem fin_facts {V : Finset (EuclideanSpace ℝ (Fin 3))} {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : ∀ v ∈ V, ‖v‖ = 1)
    (hY : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) :
    (∀ v ∈ V, volume (Y v) ≠ ⊤) ∧ volume (⋃ v ∈ V, Y v) ≠ ⊤ := by
  have hf : ∀ v ∈ V, volume (Y v) ≠ ⊤ := fun v hv =>
    (((measure_mono (hY v hv).2).trans (tube_vol (a v) v (hV v hv) hδ hδ1)).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact ⟨hf, ((measure_biUnion_finset_le V Y).trans_lt (ENNReal.sum_lt_top.mpr fun v hv =>
      (hf v hv).lt_top)).ne⟩

theorem lower_mass {V : Finset (EuclideanSpace ℝ (Fin 3))} {Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))} {e d : ℝ} (he : 0 ≤ e) (hd : 0 < d)
    (hM : e * (V.card : ℝ) * d ≤ ∑ v ∈ V, volume.real (Y v))
    (hY : ∀ v ∈ V, volume.real (Y v) ≤ 80 * d) :
    e * (V.card : ℝ) ≤ 160 * (((V.filter fun v => e / 2 * d ≤ volume.real (Y v)).card : ℕ) : ℝ) := by
  have k1 : ∀ v ∈ V, volume.real (Y v) ≤
      (if e / 2 * d ≤ volume.real (Y v) then 80 * d else 0) + e / 2 * d := by
    intro v hv
    have h0 : 0 ≤ e / 2 * d := by positivity
    split_ifs with h
    · linarith [hY v hv]
    · linarith [not_le.mp h]
  have k2 := hM.trans (Finset.sum_le_sum k1)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at k2
  refine le_of_mul_le_mul_right ?_ hd
  linarith

open Classical in
/-- Passage from pointwise-dense shadings above `ε` to averaged-mass shadings above `ε`. -/
theorem avg_of_loc {ε : ℝ}
    (hup : ∀ ε' : ℝ, ε < ε' →
      ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
        (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
        ‖u‖ = 1 →
        (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
        (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
        (∀ v ∈ V, MeasurableSet (Y v) ∧
          Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v)) ∧
          ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (Y v)) →
        ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v))
    (ε' : ℝ) (hε' : ε < ε') :
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
        (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
        ‖u‖ = 1 →
        (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
        (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
        (∀ v ∈ V, MeasurableSet (Y v) ∧
          Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
        ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
        ENNReal.ofReal (δ ^ ε' * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨η₀, hη₀, d₀, hd₀, G⟩ := hup ((ε' + ε) / 2) (by linarith)
  obtain ⟨d₁, hd₁, G1⟩ := small_pow (c := η₀ / 2) (K := 2) (by linarith) (by norm_num)
  obtain ⟨d₂, hd₂, G2⟩ := small_pow (c := (ε' - ε) / 4) (K := 160) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₀ / 2) ((ε' - ε) / 4) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₀ / 2 := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ (ε' - ε) / 4 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨η, hη0, min (min d₀ 1) (min d₁ d₂), lt_min (lt_min hd₀ one_pos) (lt_min hd₁ hd₂), ?_⟩
  intro δ hδ hlt u V a Y hu hV hsep ha hY hM
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl0, hl1⟩, hl2, hl3⟩ := hlt
  have hδ1 : δ ≤ 1 := hl1.le
  obtain ⟨hf, _⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  rw [mass_real hf] at hM
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  have hd2 : 0 < δ ^ 2 := by positivity
  have hc := lower_mass hE.le hd2 hM (fun v hv => ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono (hY v hv).2).trans (tube_vol (a v) v (hV v hv).1 hδ hδ1)))
  obtain ⟨C, hC⟩ : ∃ C : Finset (EuclideanSpace ℝ (Fin 3)), C = V.filter fun v => δ ^ η / 2 * δ ^ 2 ≤ volume.real (Y v) :=
    ⟨_, rfl⟩
  rw [← hC] at hc
  have hCV : ∀ v ∈ C, v ∈ V ∧ δ ^ η / 2 * δ ^ 2 ≤ volume.real (Y v) := fun v hv => by
    rw [hC] at hv; exact Finset.mem_filter.mp hv
  have hp : δ ^ η₀ ≤ δ ^ η / 2 := by
    have e : δ ^ η₀ = δ ^ (η₀ / 2) * δ ^ (η₀ / 2) := by rw [← Real.rpow_add hδ, add_halves]
    have l : δ ^ (η₀ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηa
    have p : 0 < δ ^ (η₀ / 2) := Real.rpow_pos_of_pos hδ _
    have q := G1 δ hδ hl2
    rw [e]
    nlinarith
  have key := G δ hδ hl0 u C a Y hu (fun v hv => hV v (hCV v hv).1)
    (fun v hv w hw => hsep v (hCV v hv).1 w (hCV w hw).1) (fun v hv => ha v (hCV v hv).1)
    (fun v hv => ⟨(hY v (hCV v hv).1).1, (hY v (hCV v hv).1).2,
      (ENNReal.ofReal_le_iff_le_toReal (hf v (hCV v hv).1)).mpr
        ((mul_le_mul_of_nonneg_right hp hd2.le).trans (hCV v hv).2)⟩)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (key.trans (measure_mono (Set.biUnion_subset_biUnion_left fun v hv => (hCV v hv).1)))
  refine mul_le_mul_of_nonneg_right ?_ hd2.le
  have e : δ ^ ε' ≤ δ ^ ((ε' + ε) / 2) * δ ^ ((ε' - ε) / 4) * δ ^ η := by
    rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have q := G2 δ hδ hl3
  have p1 : 0 < δ ^ ((ε' + ε) / 2) := Real.rpow_pos_of_pos hδ _
  have p2 : 0 < δ ^ ((ε' - ε) / 4) := Real.rpow_pos_of_pos hδ _
  have hN : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
  calc δ ^ ε' * (V.card : ℝ)
      ≤ (δ ^ ((ε' + ε) / 2) * δ ^ ((ε' - ε) / 4) * δ ^ η) * V.card := by gcongr
    _ = δ ^ ((ε' + ε) / 2) * δ ^ ((ε' - ε) / 4) * (δ ^ η * V.card) := by ring
    _ ≤ δ ^ ((ε' + ε) / 2) * δ ^ ((ε' - ε) / 4) * (160 * C.card) := by gcongr
    _ = δ ^ ((ε' + ε) / 2) * C.card * (δ ^ ((ε' - ε) / 4) * 160) := by ring
    _ ≤ δ ^ ((ε' + ε) / 2) * C.card * 1 := by gcongr
    _ = _ := mul_one _

theorem levels {δ x N : ℝ} {k : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : δ ^ 2 * N ≤ 25)
    (hk : (2 : ℝ) ^ k ≤ N) (hx : 0 ≤ x) (h : x * (4 * (Real.logb 2 (1 / δ) + 1)) ≤ 1) :
    x * ((k : ℝ) + 1) ≤ 2 := by
  have h1 : (k : ℝ) ≤ 5 + 2 * Real.logb 2 (1 / δ) := by
    have e : (5 : ℝ) + 2 * Real.logb 2 (1 / δ) = Real.logb 2 (32 * (1 / δ) ^ 2) := by
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
        show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast
      ring
    rw [e, Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast, div_pow,
      one_pow, mul_one_div, le_div_iff₀ (by positivity)]
    have : 2 ^ k * δ ^ 2 ≤ N * δ ^ 2 := by gcongr
    linarith
  have h2 : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  calc x * ((k : ℝ) + 1) ≤ x * (2 * (4 * (Real.logb 2 (1 / δ) + 1))) := by
        gcongr
        linarith
    _ = 2 * (x * (4 * (Real.logb 2 (1 / δ) + 1))) := by ring
    _ ≤ 2 := by linarith

open Classical in
/-- Dyadic pigeonhole on point multiplicity for non-sticky plany broad families. -/
theorem regular (ε ζ κ θ α : ℝ)
    (h : ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
        (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
        ‖u‖ = 1 →
        (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
        (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
        (∀ v ∈ V, MeasurableSet (Y v) ∧
          Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
        ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
        ((∃ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j ∧ ∀ v ∈ V,
            ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ) ≤
              δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) ∧
          (∃ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
            Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) ∧
          (∀ (x w : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
            ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
              δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧
          (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v,
            μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)) →
        ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
        (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
        (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        ‖u‖ = 1 →
        (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
        (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
        (∀ v ∈ V, MeasurableSet (Y v) ∧
          Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
        ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
        (∃ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j ∧ ∀ v ∈ V,
          ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ) ≤
            δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) →
        Measurable n → (∀ x, ‖n x‖ = 1) →
        (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) →
        (∀ (x w : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
          ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
            δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) →
        ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨η₂, hη₂, d₂, hd₂, G⟩ := h
  obtain ⟨d₃, hd₃, hd₃1, G3⟩ := log_absorb (η₂ / 4) (by linarith)
  obtain ⟨d₄, hd₄, G4⟩ := small_pow (c := η₂ / 4) (K := 2) (by linarith) (by norm_num)
  refine ⟨η₂ / 2, by linarith, min d₂ (min d₃ d₄), lt_min hd₂ (lt_min hd₃ hd₄), ?_⟩
  intro δ hδ hlt u V a Y n hu hV hsep ha hY hM hns hn hn1 hpl hbr
  simp only [lt_min_iff] at hlt
  obtain ⟨hl2, hl3, hl4⟩ := hlt
  have hδ1 : δ ≤ 1 := (hl3.trans_le hd₃1).le
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  obtain ⟨hf, _⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  rw [mass_real hf] at hM
  have hcuts := fun k : ℕ => cut V Y hm hf fun _ P => Nat.log 2 P.card = k
  choose Z hZY hZm hZi hZs using hcuts
  have hZf : ∀ k, ∀ v ∈ V, volume (Z k v) ≠ ⊤ := fun k v hv =>
    measure_ne_top_of_subset (hZY k v) (hf v hv)
  have htot : ∑ k ∈ Finset.range (Nat.log 2 V.card + 1), ∑ v ∈ V, volume.real (Z k v) =
      ∑ v ∈ V, volume.real (Y v) := by
    rw [mass_pat V Y hm hf, Finset.sum_congr rfl fun k _ => hZs k, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hPV := Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
    rw [Finset.sum_eq_single_of_mem (Nat.log 2 P.card) (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_le_card hPV))))]
    · simp
    · intro k _ hk; simp [hk.symm]
  have hlev : δ ^ (η₂ / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ) ≤ 2 := by
    refine levels hδ hδ1 (card_25 hδ hδ1 hu hV hsep) ?_ (Real.rpow_nonneg hδ.le _) (G3 δ hδ hl3)
    exact_mod_cast Nat.pow_log_le_self 2 hVne.card_pos.ne'
  obtain ⟨k, _, hk⟩ : ∃ k ∈ Finset.range (Nat.log 2 V.card + 1),
      δ ^ η₂ * (V.card : ℝ) * δ ^ 2 ≤ ∑ v ∈ V, volume.real (Z k v) := by
    refine Finset.exists_le_of_sum_le ⟨0, by simp⟩ ?_
    rw [htot, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_trans ?_ hM
    have e : δ ^ η₂ = δ ^ (η₂ / 2) * (δ ^ (η₂ / 4) * δ ^ (η₂ / 4)) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]; congr 1; ring
    have p1 : 0 < δ ^ (η₂ / 2) := Real.rpow_pos_of_pos hδ _
    have p2 : 0 < δ ^ (η₂ / 4) := Real.rpow_pos_of_pos hδ _
    have q := G4 δ hδ hl4
    push_cast
    rw [e]
    calc _ = δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 *
          (δ ^ (η₂ / 4) * (δ ^ (η₂ / 4) * ((Nat.log 2 V.card : ℕ) + 1 : ℝ))) := by ring
      _ ≤ δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 * (δ ^ (η₂ / 4) * 2) := by gcongr
      _ ≤ δ ^ (η₂ / 2) * (V.card : ℝ) * δ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have hZeq : ∀ v ∈ V, ∀ x ∈ Z k v, (∀ w ∈ V, (x ∈ Z k w ↔ x ∈ Y w)) ∧
      Nat.log 2 (Classical.choose pat_ex V Y x).card = k := by
    intro v hv x hx
    have h0 := ((hZi k v hv x).mp hx).2
    exact ⟨fun w hw => ⟨fun h => hZY k w h, fun h => (hZi k w hw x).mpr ⟨h, h0⟩⟩, h0⟩
  have hset : ∀ v ∈ V, ∀ x ∈ Z k v, {w | w ∈ V ∧ x ∈ Z k w} = {w | w ∈ V ∧ x ∈ Y w} := by
    intro v hv x hx; ext w; exact and_congr_right fun hw => (hZeq v hv x hx).1 w hw
  refine (G δ hδ hl2 u V a (Z k) hu hV hsep ha
    (fun v hv => ⟨hZm k v hv, (hZY k v).trans (hY v hv).2⟩) ((mass_real (hZf k) _).mpr hk)
    ⟨hns, ⟨n, hn, hn1, fun v hv x hx => hpl v hv x (hZY k v hx)⟩, ?_, ?_⟩).trans
    (measure_mono (Set.iUnion₂_mono fun v _ => hZY k v))
  · intro x w ρ hρ hρ1
    by_cases hx : ∃ v ∈ V, x ∈ Z k v
    · obtain ⟨v, hv, hxv⟩ := hx
      rw [hset v hv x hxv]
      have b3 : ({v | v ∈ V ∧ x ∈ Z k v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) :=
        Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hZY k z hz.2.1, hz.2.2⟩)
          (V.finite_toSet.subset fun z hz => hz.1))
      exact b3.trans (hbr x w ρ hρ hρ1)
    · have e : {v | v ∈ V ∧ x ∈ Z k v ∧ ‖v - w‖ ≤ ρ} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
      rw [e, Set.ncard_empty, Nat.cast_zero]
      have h1 : 0 < δ ^ (-α) := Real.rpow_pos_of_pos hδ _
      have h2 : 0 ≤ ρ ^ θ := Real.rpow_nonneg (hδ.le.trans hρ) _
      positivity
  · refine ⟨2 ^ k, by positivity, fun v hv x hx => ?_⟩
    rw [hset v hv x hx]
    have e1 : {w | w ∈ V ∧ x ∈ Y w} = ↑(Classical.choose pat_ex V Y x) := by
      ext z; simp [mem_pat]
    rw [e1, Set.ncard_coe_finset]
    have h0 := (hZeq v hv x hx).2
    have hne : (Classical.choose pat_ex V Y x).card ≠ 0 :=
      Finset.card_ne_zero_of_mem (mem_pat.mpr ⟨hv, hZY k v hx⟩)
    have l1 := Nat.pow_log_le_self 2 hne
    have l2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Classical.choose pat_ex V Y x).card
    rw [h0] at l1 l2
    refine ⟨by exact_mod_cast l1, ?_⟩
    have l3 : ((Classical.choose pat_ex V Y x).card : ℝ) < 2 ^ (k + 1) := by exact_mod_cast l2
    rw [pow_succ] at l3
    linarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- Broad non-sticky case without a plane condition: transversal triples use `H1`. -/
theorem broad_of (h1 : H1) (ε ζ θ α : ℝ) (hε : 0 < ε) (hα : 0 < α)
    (hh : ∀ κ : ℝ, 0 < κ →
      ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
        (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)))
        (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        ‖u‖ = 1 →
        (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
        (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
        (∀ v ∈ V, MeasurableSet (Y v) ∧
          Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
        ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
        (∃ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j ∧ ∀ v ∈ V,
          ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ) ≤
            δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) →
        Measurable n → (∀ x, ‖n x‖ = 1) →
        (∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) →
        (∀ (x w : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
          ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
            δ ^ (-(α + α)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) →
        ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (u : EuclideanSpace ℝ (Fin 3)) (V : Finset (EuclideanSpace ℝ (Fin 3)))
        (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))),
        ‖u‖ = 1 →
        (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
        (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
        (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
        (∀ v ∈ V, MeasurableSet (Y v) ∧
          Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
        ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
        (∃ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j ∧ ∀ v ∈ V,
          ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ) ≤
            δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) →
        (∀ (x w : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
          ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
            δ ^ (-α) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) →
        ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
  obtain ⟨κ, hκ, d₁, hd₁, G1⟩ := h1 (ε / 8) (by linarith)
  obtain ⟨η₂, hη₂, d₂, hd₂, G2⟩ := hh (κ / 2) (by linarith)
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := ε / 4) (K := 6400) (by linarith) (by norm_num)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := η₂ / 2) (K := 8) (by linarith) (by norm_num)
  obtain ⟨d₇, hd₇, G7⟩ := small_pow (c := α) (K := 4) hα (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₂ / 2) (ε / 16) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₂ / 2 := by rw [hη]; exact min_le_left _ _
  have hηc : η ≤ ε / 16 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨η, hη0, min (min d₁ d₂) (min (min 1 d₇) (min d₅ d₆)),
    lt_min (lt_min hd₁ hd₂) (lt_min (lt_min one_pos hd₇) (lt_min hd₅ hd₆)), ?_⟩
  intro δ hδ hlt u V a Y hu hV hsep ha hY hM hns hbr
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl1, hl2⟩, ⟨hl3, hl7⟩, hl5, hl6⟩ := hlt
  have hδ1 : δ ≤ 1 := hl3.le
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · simp
  have hN : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  obtain ⟨hf, hUf⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hE : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  rw [mass_real hf, mass_pat V Y hm hf] at hM
  set S0 : Finset (Finset (EuclideanSpace ℝ (Fin 3))) := V.powerset.filter fun P => P.Nonempty
  have hS0 : ∀ P ∈ S0, P.Nonempty := fun P hP => (Finset.mem_filter.mp hP).2
  have hS0V : ∀ P ∈ S0, P ⊆ V := fun P hP =>
    Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  let m : Finset (EuclideanSpace ℝ (Fin 3)) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  have hmass : δ ^ η * (δ ^ 2 * V.card) ≤ ∑ P ∈ S0, m P * P.card :=
    le_trans (le_of_eq (by ring)) hM
  have hMpos : 0 < ∑ P ∈ S0, m P * P.card := lt_of_lt_of_le (by positivity) hmass
  have hssq : (δ ^ (κ / 2)) ^ 2 = δ ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
    congr 1; push_cast; ring
  let T : Finset (EuclideanSpace ℝ (Fin 3)) → Prop := fun P => (P.card : ℝ) ^ 3 / 2 ≤
    ((P ×ˢ P ×ˢ P).filter fun p => δ ^ κ ≤ |((p.1 1 * p.2.1 2 - p.1 2 * p.2.1 1) * p.2.2 0
            + (p.1 2 * p.2.1 0 - p.1 0 * p.2.1 2) * p.2.2 1
            + (p.1 0 * p.2.1 1 - p.1 1 * p.2.1 0) * p.2.2 2)|).card
  have hsplit : ∑ P ∈ S0.filter T, m P * P.card + ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card =
      ∑ P ∈ S0, m P * P.card := Finset.sum_filter_add_sum_filter_not _ _ _
  by_cases hA : (∑ P ∈ S0, m P * P.card) / 2 ≤ ∑ P ∈ S0.filter T, m P * P.card
  · have hSA : ∀ P ∈ S0.filter T, P.Nonempty := fun P hP => hS0 P (Finset.mem_filter.mp hP).1
    have hB0 : 0 < δ ^ (-(ε / 8)) * √((δ ^ 2 * (V.card : ℝ)) ^ 3) := by positivity
    have k1 := tri_sum V (fun v => thickening δ (affineSegment ℝ (a v) (a v + v))) Y hm hf
      (fun v hv => (hY v hv).2) (S0.filter T) hSA hB0.le
      (fun P hP => (Finset.mem_filter.mp hP).2) (G1 δ hδ hl1 u V a hu hV hsep ha)
    have k2 : ∑ P ∈ S0.filter T, m P ≤ volume.real (⋃ v ∈ V, Y v) := by
      rw [← fam_vol Y V hm hf _ hSA]
      refine measureReal_mono (fun x hx => ?_) hUf
      obtain ⟨v, hv⟩ := hSA _ hx
      exact Set.mem_iUnion₂.mpr ⟨v, (mem_pat.mp hv).1, (mem_pat.mp hv).2⟩
    have k3 := interp (S0.filter T) m (fun P => (P.card : ℝ)) (fun P _ => hm0 P)
      (fun P _ => Nat.cast_nonneg _) hMpos hB0 hA k2 k1
    have hq1 : δ ^ 2 * (V.card : ℝ) ≤ 25 := card_25 hδ hδ1 hu hV hsep
    have k4 := fin_arithA hδ hδ1 hε hηc (by positivity) hq1 hmass (G5 δ hδ hl5) k3
    refine (ENNReal.ofReal_le_iff_le_toReal hUf).mpr (le_trans (le_of_eq ?_) k4)
    ring
  · push Not at hA
    have hs0 : 0 < δ ^ (κ / 2) := Real.rpow_pos_of_pos hδ _
    have hex : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), ∃ n : EuclideanSpace ℝ (Fin 3), ‖n‖ = 1 ∧ (P ∈ S0 → ¬ T P →
        (P.card : ℝ) ≤ 4 * ((P.filter fun v => |inner ℝ v n| ≤ δ ^ (κ / 2)).card : ℝ)) := by
      intro P
      by_cases hP : P ∈ S0 ∧ ¬ T P
      · obtain ⟨hP0, hPT⟩ := hP
        obtain ⟨n, hn, hn2⟩ := plane_exists P (fun v hv => (hV v (hS0V P hP0 hv)).1) (hS0 P hP0) hs0
          (by rw [hssq]; exact not_le.mp hPT)
        exact ⟨n, hn, fun _ _ => hn2⟩
      · exact ⟨u, hu, fun h h' => absurd ⟨h, h'⟩ hP⟩
    choose g hg1 hg2 using hex
    obtain ⟨Z, hZY, hZm, hZi, hZs⟩ := cut V Y hm hf fun v P => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)
    have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZY v) (hf v hv)
    have hfl : ∀ P, ¬ T P → (P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)) =
        P.filter fun v => |inner ℝ v (g P)| ≤ δ ^ (κ / 2) := by
      intro P hP; simp only [hP, not_false_eq_true, true_and]
    have hZmass : (∑ P ∈ S0, m P * P.card) / 8 ≤ ∑ v ∈ V, volume.real (Z v) := by
      have hZs' : ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ S0,
          m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ) := by
        convert hZs
      rw [hZs']
      have k1 : ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card ≤ ∑ P ∈ S0.filter (fun P => ¬ T P),
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) := by
        refine Finset.sum_le_sum fun P hP => ?_
        obtain ⟨hP0, hPT⟩ := Finset.mem_filter.mp hP
        rw [hfl P hPT]
        have := mul_le_mul_of_nonneg_left (hg2 P hP0 hPT) (hm0 P)
        linarith
      have k2 : ∑ P ∈ S0.filter (fun P => ¬ T P),
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) ≤
          ∑ P ∈ S0,
          4 * (m P * ((P.filter fun v => ¬ T P ∧ |inner ℝ v (g P)| ≤ δ ^ (κ / 2)).card : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg (hm0 P) (Nat.cast_nonneg _))
      have k3 := (k1.trans k2).trans_eq (Finset.mul_sum _ _ _).symm
      have k4 : (∑ P ∈ S0, m P * P.card) / 2 < ∑ P ∈ S0.filter (fun P => ¬ T P), m P * P.card := by
        linarith
      linarith
    have hη2 : δ ^ η₂ * 8 ≤ δ ^ η := by
      have e : δ ^ η₂ = δ ^ (η₂ / 2) * δ ^ (η₂ / 2) := by rw [← Real.rpow_add hδ, add_halves]
      have l : δ ^ (η₂ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηa
      have p : 0 < δ ^ (η₂ / 2) := Real.rpow_pos_of_pos hδ _
      have q := G6 δ hδ hl6
      rw [e]; nlinarith
    have key := G2 δ hδ hl2 u V a Z (fun x => g (Classical.choose pat_ex V Y x)) hu hV hsep ha
      (fun v hv => ⟨hZm v hv, (hZY v).trans (hY v hv).2⟩)
      ((mass_real hZf _).mpr (by
        refine le_trans ?_ hZmass
        have : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right hη2 this
        linarith)) hns
      (fun s _ => meas_pat Y V hm fun P => g P ∈ s) (fun x => hg1 _)
      (fun v hv x hx => ((hZi v hv x).mp hx).2.2)
      (by
        intro x w ρ hρ hρ1
        have hr0 : 0 ≤ ρ ^ θ := Real.rpow_nonneg (hδ.le.trans hρ) _
        have hd0 : 0 < δ ^ (-α) := Real.rpow_pos_of_pos hδ _
        by_cases hx : ∃ v ∈ V, x ∈ Z v
        · obtain ⟨v, hv, hxv⟩ := hx
          obtain ⟨hxY, hxT, _⟩ := (hZi v hv x).mp hxv
          have hP0 : Classical.choose pat_ex V Y x ∈ S0 := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr fun w hw => (mem_pat.mp hw).1, ⟨v, mem_pat.mpr ⟨hv, hxY⟩⟩⟩
          have b1 := hbr x w ρ hρ hρ1
          have b2 := hg2 _ hP0 hxT
          have e1 : {v | v ∈ V ∧ x ∈ Y v} = ↑(Classical.choose pat_ex V Y x) := by
            ext z; simp [mem_pat]
          have e2 : {v | v ∈ V ∧ x ∈ Z v} =
              ↑((Classical.choose pat_ex V Y x).filter fun v => |inner ℝ v (g (Classical.choose pat_ex V Y x))| ≤ δ ^ (κ / 2)) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_pat]
            constructor
            · rintro ⟨h1, h2⟩
              have := (hZi z h1 x).mp h2
              exact ⟨⟨h1, this.1⟩, this.2.2⟩
            · rintro ⟨⟨h1, h2⟩, h3⟩
              exact ⟨h1, (hZi z h1 x).mpr ⟨h2, hxT, h3⟩⟩
          rw [e1, Set.ncard_coe_finset] at b1
          rw [e2, Set.ncard_coe_finset]
          have b3 : ({v | v ∈ V ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
              ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) :=
            Nat.cast_le.mpr (Set.ncard_le_ncard (fun z hz => ⟨hz.1, hZY z hz.2.1, hz.2.2⟩)
              (V.finite_toSet.subset fun z hz => hz.1))
          have b4 : δ ^ (-α) * 4 ≤ δ ^ (-(α + α)) := by
            have e : δ ^ (-(α + α)) = δ ^ (-α) * δ ^ (-α) := by
              rw [← Real.rpow_add hδ]; congr 1; ring
            have q := G7 δ hδ hl7
            have q1 : 4 ≤ δ ^ (-α) := by
              rw [Real.rpow_neg hδ.le, le_inv_comm₀ (by norm_num) (Real.rpow_pos_of_pos hδ _)]
              linarith
            rw [e]; gcongr
          refine b3.trans (b1.trans ?_)
          generalize (((Classical.choose pat_ex V Y x).filter fun v => |inner ℝ v (g (Classical.choose pat_ex V Y x))| ≤ δ ^ (κ / 2)).card : ℝ) = K
            at b2 ⊢
          have hK : 0 ≤ K := by
            have : (0 : ℝ) ≤ ((Classical.choose pat_ex V Y x).card : ℝ) := Nat.cast_nonneg _
            linarith
          calc _ ≤ δ ^ (-α) * ρ ^ θ * (4 * K) := mul_le_mul_of_nonneg_left b2 (by positivity)
            _ = (δ ^ (-α) * 4) * ρ ^ θ * K := by ring
            _ ≤ _ := by gcongr
        · have e : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ} = ∅ :=
            Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
          rw [e, Set.ncard_empty, Nat.cast_zero]
          have : 0 < δ ^ (-(α + α)) := Real.rpow_pos_of_pos hδ _
          positivity)
    exact key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hZY v))

set_option maxHeartbeats 1000000 in
open Classical in
theorem main : H1 → H2 → H3 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3
  dsimp only [OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2]
  intro ε hε hε2 hup ζ hζ
  have hall := avg_of_loc hup
  obtain ⟨σ, hσ, hσ1, ε₁, hε₁, hε₁ε, h2'⟩ := h2 ε hε hε2 (fun ε' hε' => by
    obtain ⟨η, hη, d, hd, G⟩ := hall ε' hε'
    exact ⟨η, hη, d, hd, fun δ hδ hlt u V a Y e1 e2 e3 e4 e5 e6 _ =>
      G δ hδ hlt u V a Y e1 e2 e3 e4 e5 e6⟩) ζ hζ
  have hεp : ε < ε * (1 + σ / 8) := by nlinarith
  obtain ⟨η₃, hη₃, d₃, hd₃, G3⟩ := h3 (ε * (1 + σ / 8)) (by positivity) (by
    obtain ⟨η, hη, d, hd, G⟩ := hall _ hεp
    exact ⟨η, hη, d, hd, fun δ hδ hlt u V a Y e1 e2 e3 e4 e5 e6 _ =>
      G δ hδ hlt u V a Y e1 e2 e3 e4 e5 e6⟩) (σ / 2) (by linarith) (by linarith)
    ((1 - σ / 4) * ε) (by
      have : 0 < σ * ε := by positivity
      have : 0 < σ * σ * ε := by positivity
      nlinarith)
  have hα0 : 0 < σ / 2 * (η₃ / 4) := by positivity
  obtain ⟨η₄, hη₄, d₄, hd₄, G4⟩ := broad_of h1 ε₁ ζ (η₃ / 4) (σ / 2 * (η₃ / 4)) hε₁ hα0
    (fun κ hκ => by
      have e : σ / 2 * (η₃ / 4) + σ / 2 * (η₃ / 4) = σ * (η₃ / 4) := by ring
      rw [e]
      exact regular ε₁ ζ κ (η₃ / 4) (σ * (η₃ / 4)) (h2' κ hκ (η₃ / 4) (by linarith)))
  refine ⟨max ε₁ ((1 - σ / 4) * ε), lt_max_of_lt_left hε₁,
    max_lt hε₁ε (by nlinarith [mul_pos hσ hε]), ?_⟩
  obtain ⟨d₅, hd₅, G5⟩ := small_pow (c := η₄ / 2) (K := 2) (by linarith) (by norm_num)
  obtain ⟨d₆, hd₆, G6⟩ := small_pow (c := η₃ / 4) (K := 2) (by linarith) (by norm_num)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₃ / 4) (η₄ / 2) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by linarith) (by linarith)
  have hηa : η ≤ η₃ / 4 := by rw [hη]; exact min_le_left _ _
  have hηb : η ≤ η₄ / 2 := by rw [hη]; exact min_le_right _ _
  clear hη
  refine ⟨η, hη0, min (min d₃ d₄) (min 1 (min d₅ d₆)),
    lt_min (lt_min hd₃ hd₄) (lt_min one_pos (lt_min hd₅ hd₆)), ?_⟩
  intro δ hδ hlt u V a Y hu hV hsep ha hY hns
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨hl3, hl4⟩, hl1, hl5, hl6⟩ := hlt
  have hδ1 : δ ≤ 1 := hl1.le
  have hY2 : ∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v)) :=
    fun v hv => ⟨(hY v hv).1, (hY v hv).2.1⟩
  have hM : ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v hv => (hY v hv).2.2)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; ring
  obtain ⟨hf, _⟩ := fin_facts hδ hδ1 (fun v hv => (hV v hv).1) hY2
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  have hN : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
  rw [mass_real hf, mass_pat V Y hm hf] at hM
  set S0 : Finset (Finset (EuclideanSpace ℝ (Fin 3))) := V.powerset.filter fun P => P.Nonempty
  let m : Finset (EuclideanSpace ℝ (Fin 3)) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  let B : Finset (EuclideanSpace ℝ (Fin 3)) → Prop := fun P => ∀ (w : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
    ((P.filter fun v => ‖v - w‖ ≤ ρ).card : ℝ) ≤ δ ^ (-(σ / 2 * (η₃ / 4))) * ρ ^ (η₃ / 4) * (P.card : ℝ)
  have hex : ∀ P : Finset (EuclideanSpace ℝ (Fin 3)), ∃ (w : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ), ¬ B P → δ ≤ ρ ∧ ρ ≤ 1 ∧
      δ ^ (-(σ / 2 * (η₃ / 4))) * ρ ^ (η₃ / 4) * (P.card : ℝ) < ((P.filter fun v => ‖v - w‖ ≤ ρ).card : ℝ) := by
    intro P
    by_cases hP : B P
    · exact ⟨0, 0, fun h => absurd hP h⟩
    · have hP' := hP
      simp only [B] at hP'
      push Not at hP'
      obtain ⟨w, ρ, g1, g2, g3⟩ := hP'
      exact ⟨w, ρ, fun _ => ⟨g1, g2, g3⟩⟩
  choose q r hqr using hex
  have hr12 : ∀ P, ¬ B P → r P ≤ δ ^ (σ / 2) := by
    intro P hP
    obtain ⟨g1, _, g3⟩ := hqr P hP
    have g4 : ((P.filter fun v => ‖v - q P‖ ≤ r P).card : ℝ) ≤ P.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have hP0 : (0 : ℝ) < P.card := by
      rcases (Nat.cast_nonneg (α := ℝ) P.card).eq_or_lt with h | h
      · rw [← h] at g3 g4; linarith
      · exact h
    have g5 : δ ^ (-(σ / 2 * (η₃ / 4))) * r P ^ (η₃ / 4) < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hP0.le
      linarith
    rw [Real.rpow_neg hδ.le, inv_mul_lt_iff₀ (Real.rpow_pos_of_pos hδ _), mul_one] at g5
    have g6 : δ ^ (σ / 2 * (η₃ / 4)) = (δ ^ (σ / 2)) ^ (η₃ / 4) := by
      rw [← Real.rpow_mul hδ.le]
    rw [g6] at g5
    exact ((Real.rpow_lt_rpow_iff (hδ.le.trans g1) (Real.rpow_nonneg hδ.le _)
      (by linarith)).mp g5).le
  have hshare : ∀ P, ¬ B P → δ ^ (η₃ / 4) * (P.card : ℝ) ≤
      ((P.filter fun v => ‖v - q P‖ ≤ r P).card : ℝ) := by
    intro P hP
    obtain ⟨g1, _, g3⟩ := hqr P hP
    refine le_trans ?_ g3.le
    have k1 : δ ^ (η₃ / 4) ≤ r P ^ (η₃ / 4) := Real.rpow_le_rpow hδ.le g1 (by linarith)
    have k2 : 1 ≤ δ ^ (-(σ / 2 * (η₃ / 4))) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
    have k3 : δ ^ (η₃ / 4) ≤ δ ^ (-(σ / 2 * (η₃ / 4))) * r P ^ (η₃ / 4) := by
      have : 0 ≤ r P ^ (η₃ / 4) := Real.rpow_nonneg (hδ.le.trans g1) _
      nlinarith
    exact mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _)
  obtain ⟨Z, hZY, hZm, hZi, hZs⟩ := cut V Y hm hf fun _ P => B P
  obtain ⟨X, hXY, hXm, hXi, hXs⟩ := cut V Y hm hf fun v P => ¬ B P ∧ ‖v - q P‖ ≤ r P
  have hZf : ∀ v ∈ V, volume (Z v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hZY v) (hf v hv)
  have hXf : ∀ v ∈ V, volume (X v) ≠ ⊤ := fun v hv => measure_ne_top_of_subset (hXY v) (hf v hv)
  have hD : 0 < δ ^ (η₃ / 4) := Real.rpow_pos_of_pos hδ _
  have hsum : δ ^ (η₃ / 4) * ∑ P ∈ S0, m P * P.card ≤
      δ ^ (η₃ / 4) * ∑ v ∈ V, volume.real (Z v) + ∑ v ∈ V, volume.real (X v) := by
    have hZs' : ∑ v ∈ V, volume.real (Z v) = ∑ P ∈ S0,
        m P * ((P.filter fun _ => B P).card : ℝ) := by convert hZs
    have hXs' : ∑ v ∈ V, volume.real (X v) = ∑ P ∈ S0,
        m P * ((P.filter fun v => ¬ B P ∧ ‖v - q P‖ ≤ r P).card : ℝ) := by convert hXs
    rw [hZs', hXs', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    by_cases hP : B P
    · have e1 : (P.filter fun _ => B P) = P := Finset.filter_true_of_mem fun _ _ => hP
      rw [e1]
      have : 0 ≤ m P * ((P.filter fun v => ¬ B P ∧ ‖v - q P‖ ≤ r P).card : ℝ) :=
        mul_nonneg (hm0 P) (Nat.cast_nonneg _)
      exact le_add_of_nonneg_right this
    · have e2 : (P.filter fun v => ¬ B P ∧ ‖v - q P‖ ≤ r P) = P.filter fun v => ‖v - q P‖ ≤ r P := by
        simp only [hP, not_false_eq_true, true_and]
      rw [e2]
      have k1 := mul_le_mul_of_nonneg_left (hshare P hP) (hm0 P)
      have k2 : 0 ≤ δ ^ (η₃ / 4) * (m P * ((P.filter fun _ => B P).card : ℝ)) :=
        mul_nonneg hD.le (mul_nonneg (hm0 P) (Nat.cast_nonneg _))
      refine le_trans (le_of_eq ?_) (k1.trans (le_add_of_nonneg_left k2))
      ring
  have hNd : 0 ≤ (V.card : ℝ) * δ ^ 2 := by positivity
  by_cases hA : (∑ P ∈ S0, m P * P.card) / 2 ≤ ∑ v ∈ V, volume.real (Z v)
  · have k : δ ^ η₄ * 2 ≤ δ ^ η := by
      have e : δ ^ η₄ = δ ^ (η₄ / 2) * δ ^ (η₄ / 2) := by rw [← Real.rpow_add hδ, add_halves]
      have l : δ ^ (η₄ / 2) ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hηb
      have p : 0 < δ ^ (η₄ / 2) := Real.rpow_pos_of_pos hδ _
      have q5 := G5 δ hδ hl5
      rw [e]; nlinarith
    have key := G4 δ hδ hl4 u V a Z hu hV hsep ha
      (fun v hv => ⟨hZm v hv, (hZY v).trans (hY2 v hv).2⟩)
      ((mass_real hZf _).mpr (by
        refine le_trans ?_ hA
        have := mul_le_mul_of_nonneg_right k hNd
        have hM' : δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ P ∈ S0, m P * P.card := hM
        linarith)) hns
      (by
        intro x w ρ hρ hρ1
        by_cases hx : ∃ v ∈ V, x ∈ Z v
        · obtain ⟨v, hv, hxv⟩ := hx
          obtain ⟨hxY, hxB⟩ := (hZi v hv x).mp hxv
          have e2 : {v | v ∈ V ∧ x ∈ Z v} = ↑(Classical.choose pat_ex V Y x) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_pat]
            exact ⟨fun h => ⟨h.1, hZY z h.2⟩, fun h => ⟨h.1, (hZi z h.1 x).mpr ⟨h.2, hxB⟩⟩⟩
          have e3 : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ} =
              ↑((Classical.choose pat_ex V Y x).filter fun v => ‖v - w‖ ≤ ρ) := by
            ext z
            simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_pat]
            exact ⟨fun h => ⟨⟨h.1, hZY z h.2.1⟩, h.2.2⟩,
              fun h => ⟨h.1.1, (hZi z h.1.1 x).mpr ⟨h.1.2, hxB⟩, h.2⟩⟩
          rw [e2, e3, Set.ncard_coe_finset, Set.ncard_coe_finset]
          exact hxB w ρ hρ hρ1
        · have e : {v | v ∈ V ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ} = ∅ :=
            Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
          rw [e, Set.ncard_empty, Nat.cast_zero]
          have h1 : 0 < δ ^ (-(σ / 2 * (η₃ / 4))) := Real.rpow_pos_of_pos hδ _
          have h2 : 0 ≤ ρ ^ (η₃ / 4) := Real.rpow_nonneg (hδ.le.trans hρ) _
          positivity)
    exact bnd_mono hδ hδ1 (le_max_left _ _) hN
      (key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hZY v)))
  · push Not at hA
    have k : δ ^ η₃ * 2 ≤ δ ^ (η₃ / 4) * δ ^ η := by
      have e : δ ^ η₃ ≤ δ ^ (η₃ / 4) * δ ^ η * δ ^ (η₃ / 4) := by
        rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
        exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
      have p : 0 < δ ^ (η₃ / 4) * δ ^ η := mul_pos hD (Real.rpow_pos_of_pos hδ _)
      have q6 := G6 δ hδ hl6
      nlinarith
    have key := G3 δ hδ hl3 u V a X hu hV hsep ha
      (fun v hv => ⟨hXm v hv, (hXY v).trans (hY2 v hv).2⟩)
      ((mass_real hXf _).mpr (by
        have := mul_le_mul_of_nonneg_right k hNd
        have hM' : δ ^ η * (V.card : ℝ) * δ ^ 2 ≤ ∑ P ∈ S0, m P * P.card := hM
        have k5 := mul_le_mul_of_nonneg_left hM' hD.le
        have k6 := mul_le_mul_of_nonneg_left hA.le hD.le
        linarith))
      (by
        intro x v hv w hw hxv hxw
        obtain ⟨_, hB, h5⟩ := (hXi v hv x).mp hxv
        obtain ⟨_, _, h6⟩ := (hXi w hw x).mp hxw
        have h7 := hr12 _ hB
        have h8 := norm_sub_le_norm_sub_add_norm_sub v (q (Classical.choose pat_ex V Y x)) w
        rw [norm_sub_rev (q (Classical.choose pat_ex V Y x)) w] at h8
        linarith)
    exact bnd_mono hδ hδ1 (le_max_right _ _) hN
      (key.trans (measure_mono (Set.iUnion₂_mono fun v _ => hXY v)))

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
