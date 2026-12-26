import OMAReductions.R_mo_265431_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265431_R1_H4_R1_H2

open OMA.S_mo_265431 MeasureTheory
open scoped ENNReal

private def NearDiskCond (S : Set ℂ) (r₀ δ : ℝ) : Prop :=
  ∃ r : ℝ, r₀ ≤ r ∧ IsCompact S ∧ Convex ℝ S ∧ 0 < r ∧
    Metric.closedBall (centroid S) r ⊆ S ∧
    S ⊆ Metric.closedBall (centroid S) (r * (1 + δ))

private lemma continuous_rotateAbout (c : ℂ) (α : ℝ) : Continuous (rotateAbout c α) := by
  unfold rotateAbout
  fun_prop

private lemma rotateAbout_neg_left (c : ℂ) (α : ℝ) (z : ℂ) :
    rotateAbout c (-α) (rotateAbout c α z) = z := by
  unfold rotateAbout
  have h1 : c + Complex.exp ((α : ℂ) * Complex.I) * (z - c) - c =
      Complex.exp ((α : ℂ) * Complex.I) * (z - c) := by ring
  rw [h1, ← mul_assoc, ← Complex.exp_add]
  have h0 : ((-α : ℝ) : ℂ) * Complex.I + (α : ℂ) * Complex.I = 0 := by
    push_cast
    ring
  rw [h0, Complex.exp_zero, one_mul]
  ring

private lemma rotateAbout_neg_right (c : ℂ) (α : ℝ) (z : ℂ) :
    rotateAbout c α (rotateAbout c (-α) z) = z := by
  simpa using rotateAbout_neg_left c (-α) z

private lemma mem_image_rotateAbout_iff (c : ℂ) (α : ℝ) (S : Set ℂ) (z : ℂ) :
    z ∈ rotateAbout c α '' S ↔ rotateAbout c (-α) z ∈ S := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [rotateAbout_neg_left]
  · intro hz
    exact ⟨rotateAbout c (-α) z, hz, rotateAbout_neg_right c α z⟩

private lemma isCompact_region {R : Set ℂ} (hK : IsCompact R) (θ : ℕ → ℝ) :
    ∀ n : ℕ, IsCompact (region R θ n)
  | 0 => hK
  | n + 1 => by
    have ih := isCompact_region hK θ n
    dsimp [region]
    split_ifs
    · exact ih.inter (ih.image (continuous_rotateAbout _ _))
    · exact isCompact_empty

private lemma convex_rotateAbout_image {S : Set ℂ} (hC : Convex ℝ S) (c : ℂ) (α : ℝ) :
    Convex ℝ (rotateAbout c α '' S) := by
  let a : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let b : ℂ := c - a * c
  let F : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => a * z
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun t x => by
        simp only [Complex.real_smul, RingHom.id_apply]
        ring }
  have hC1 : Convex ℝ (F '' S) := hC.linear_image F
  have hC2 : Convex ℝ ((fun w => b + w) '' (F '' S)) := hC1.translate b
  convert hC2 using 1
  ext w
  simp only [rotateAbout, a, b, F, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.exp ((α : ℂ) * Complex.I) * z, ⟨z, hz, rfl⟩, ?_⟩
    ring
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    ring

private lemma convex_region {R : Set ℂ} (hC : Convex ℝ R) (θ : ℕ → ℝ) :
    ∀ n : ℕ, Convex ℝ (region R θ n)
  | 0 => hC
  | n + 1 => by
    have ih := convex_region hC θ n
    dsimp [region]
    split_ifs
    · exact ih.inter (convex_rotateAbout_image ih _ _)
    · exact convex_empty

private lemma region_add (R : Set ℂ) (θ : ℕ → ℝ) (m : ℕ) :
    ∀ N : ℕ, region R θ (m + N) = region (region R θ m) (fun j => θ (m + j)) N
  | 0 => rfl
  | N + 1 => by
    have ih := region_add R θ m N
    show region R θ ((m + N) + 1) = _
    dsimp only [region]
    rw [ih]

private lemma region_congr_lt (R : Set ℂ) {θ₁ θ₂ : ℕ → ℝ} :
    ∀ {k : ℕ}, (∀ j < k, θ₁ j = θ₂ j) → region R θ₁ k = region R θ₂ k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := region_congr_lt R (k := k) (fun j hj => h j (Nat.lt_succ_of_lt hj))
    dsimp only [region]
    rw [ih, h k (Nat.lt_succ_self k)]

private noncomputable def regionFin (R : Set ℂ) (k : ℕ) (u : Fin k → ℝ) : Set ℂ :=
  region R (fun j => if h : j < k then u ⟨j, h⟩ else 0) k

private lemma region_eq_regionFin (R : Set ℂ) (θ : ℕ → ℝ) (k : ℕ) :
    region R θ k = regionFin R k (fun i : Fin k => θ i.1) := by
  apply region_congr_lt
  intro j hj
  simp [hj]

private lemma regionFin_succ (R : Set ℂ) (k : ℕ) (u : Fin (k + 1) → ℝ) :
    regionFin R (k + 1) u =
      let S := regionFin R k (fun i => u i.castSucc)
      if 0 < volume S ∧ volume S < ∞ then
        S ∩ rotateAbout (centroid S) (u (Fin.last k)) '' S
      else ∅ := by
  dsimp only [regionFin, region]
  have hpre : region R (fun j => if h : j < k + 1 then u ⟨j, h⟩ else 0) k =
      region R (fun j => if h : j < k then u ⟨j, Nat.lt_succ_of_lt h⟩ else 0) k := by
    apply region_congr_lt
    intro j hj
    have hj' : j < k + 1 := Nat.lt_succ_of_lt hj
    simp [hj, hj']
  rw [hpre]
  simp [Fin.last]

private lemma measurable_regionFin_graph {R : Set ℂ} (hK : IsCompact R) :
    ∀ k : ℕ,
      MeasurableSet {p : (Fin k → ℝ) × ℂ | p.2 ∈ regionFin R k p.1} ∧
      Measurable (fun u : Fin k → ℝ => volume (regionFin R k u)) ∧
      Measurable (fun u : Fin k → ℝ => centroid (regionFin R k u))
  | 0 => by
    have hE : MeasurableSet {p : (Fin 0 → ℝ) × ℂ | p.2 ∈ regionFin R 0 p.1} := by
      have heq : {p : (Fin 0 → ℝ) × ℂ | p.2 ∈ regionFin R 0 p.1} = Set.univ ×ˢ R := by
        ext p
        simp [regionFin, region]
      rw [heq]
      exact MeasurableSet.univ.prod hK.isClosed.measurableSet
    have hvol : Measurable (fun u : Fin 0 → ℝ => volume (regionFin R 0 u)) := by
      have : (fun u : Fin 0 → ℝ => volume (regionFin R 0 u)) = fun _ => volume R := by
        ext u; simp [regionFin, region]
      rw [this]
      exact measurable_const
    have hcent : Measurable (fun u : Fin 0 → ℝ => centroid (regionFin R 0 u)) := by
      have : (fun u : Fin 0 → ℝ => centroid (regionFin R 0 u)) = fun _ => centroid R := by
        ext u; simp [regionFin, region]
      rw [this]
      exact measurable_const
    exact ⟨hE, hvol, hcent⟩
  | k + 1 => by
    obtain ⟨hEk, hvolk, hcentk⟩ := measurable_regionFin_graph hK k
    set init : (Fin (k + 1) → ℝ) → (Fin k → ℝ) := fun u i => u i.castSucc
    have hinit : Measurable init :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc
    have hlast : Measurable (fun u : Fin (k + 1) → ℝ => u (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    have hvol_init : Measurable (fun u : Fin (k + 1) → ℝ => volume (regionFin R k (init u))) :=
      hvolk.comp hinit
    have hcent_init : Measurable (fun u : Fin (k + 1) → ℝ => centroid (regionFin R k (init u))) :=
      hcentk.comp hinit
    have hrot_meas : Measurable (fun p : (Fin (k + 1) → ℝ) × ℂ =>
        rotateAbout (centroid (regionFin R k (init p.1))) (-(p.1 (Fin.last k))) p.2) := by
      unfold rotateAbout
      have hc : Measurable (fun p : (Fin (k + 1) → ℝ) × ℂ =>
          centroid (regionFin R k (init p.1))) := hcent_init.comp measurable_fst
      have hα : Measurable (fun p : (Fin (k + 1) → ℝ) × ℂ =>
          (-(p.1 (Fin.last k)) : ℝ)) := (hlast.comp measurable_fst).neg
      have hexp : Measurable (fun p : (Fin (k + 1) → ℝ) × ℂ =>
          Complex.exp (((-(p.1 (Fin.last k)) : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp hα).mul measurable_const)
      exact hc.add (hexp.mul (measurable_snd.sub hc))
    have hE_next : MeasurableSet {p : (Fin (k + 1) → ℝ) × ℂ | p.2 ∈ regionFin R (k + 1) p.1} := by
      have heq : {p : (Fin (k + 1) → ℝ) × ℂ | p.2 ∈ regionFin R (k + 1) p.1} =
          {p | 0 < volume (regionFin R k (init p.1))} ∩
          {p | volume (regionFin R k (init p.1)) < ∞} ∩
          ((fun p : (Fin (k + 1) → ℝ) × ℂ => (init p.1, p.2)) ⁻¹'
            {q : (Fin k → ℝ) × ℂ | q.2 ∈ regionFin R k q.1}) ∩
          ((fun p : (Fin (k + 1) → ℝ) × ℂ =>
            (init p.1, rotateAbout (centroid (regionFin R k (init p.1)))
              (-(p.1 (Fin.last k))) p.2)) ⁻¹'
            {q : (Fin k → ℝ) × ℂ | q.2 ∈ regionFin R k q.1}) := by
        ext ⟨u, z⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
        rw [regionFin_succ]
        by_cases hv : 0 < volume (regionFin R k (init u)) ∧ volume (regionFin R k (init u)) < ∞
        · rw [if_pos hv]
          simp only [Set.mem_inter_iff, mem_image_rotateAbout_iff, hv.1, hv.2, true_and]
          rfl
        · rw [if_neg hv]
          simp only [Set.mem_empty_iff_false, false_iff, not_and]
          rintro ⟨⟨h1, h2⟩, _⟩ _
          exact hv ⟨h1, h2⟩
      rw [heq]
      refine (((measurableSet_lt measurable_const (hvol_init.comp measurable_fst)).inter
        (measurableSet_lt (hvol_init.comp measurable_fst) measurable_const)).inter ?_).inter ?_
      · exact hEk.preimage ((hinit.comp measurable_fst).prodMk measurable_snd)
      · exact hEk.preimage ((hinit.comp measurable_fst).prodMk hrot_meas)
    have hvol_next : Measurable (fun u : Fin (k + 1) → ℝ => volume (regionFin R (k + 1) u)) := by
      have hfn : (fun u : Fin (k + 1) → ℝ => volume (regionFin R (k + 1) u)) =
          fun u => volume (Prod.mk u ⁻¹'
            {p : (Fin (k + 1) → ℝ) × ℂ | p.2 ∈ regionFin R (k + 1) p.1}) := by
        ext u
        rfl
      rw [hfn]
      exact measurable_measure_prodMk_left hE_next
    have hint_next : Measurable (fun u : Fin (k + 1) → ℝ =>
        ∫ z in regionFin R (k + 1) u, z ∂volume) := by
      let E := {p : (Fin (k + 1) → ℝ) × ℂ | p.2 ∈ regionFin R (k + 1) p.1}
      have hsm : StronglyMeasurable (E.indicator (fun p : (Fin (k + 1) → ℝ) × ℂ => p.2)) :=
        continuous_snd.measurable.stronglyMeasurable.indicator hE_next
      have hint_sm : StronglyMeasurable
          (fun u : Fin (k + 1) → ℝ =>
            ∫ z : ℂ, E.indicator (fun p : (Fin (k + 1) → ℝ) × ℂ => p.2) (u, z) ∂volume) :=
        hsm.integral_prod_right'
      have hfn : (fun u : Fin (k + 1) → ℝ => ∫ z in regionFin R (k + 1) u, z ∂volume) =
          fun u => ∫ z : ℂ, E.indicator (fun p : (Fin (k + 1) → ℝ) × ℂ => p.2) (u, z) ∂volume := by
        ext u
        have hEu : MeasurableSet (regionFin R (k + 1) u) :=
          hE_next.preimage measurable_prodMk_left
        rw [← integral_indicator hEu]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ regionFin R (k + 1) u <;> simp [E, Set.indicator, hz]
      rw [hfn]
      exact hint_sm.measurable
    have hcent_next : Measurable (fun u : Fin (k + 1) → ℝ => centroid (regionFin R (k + 1) u)) := by
      unfold centroid
      exact (hvol_next.ennreal_toReal.inv).smul hint_next
    exact ⟨hE_next, hvol_next, hcent_next⟩

private lemma closedBall_subset_iff_rat {S : Set ℂ} (hclosed : IsClosed S) (c : ℂ)
    {r : ℝ} (hr : 0 < r) :
    Metric.closedBall c r ⊆ S ↔
      ∀ q : ℚ × ℚ, ‖((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I‖ < 1 →
        c + (r : ℂ) * (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) ∈ S := by
  constructor
  · intro hsub q hq
    apply hsub
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : c + (r : ℂ) * (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) - c =
        (r : ℂ) * (((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    nlinarith
  · intro hrat w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (1 / 2) (ε / (4 * r))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set z₁ : ℂ := ((1 - t : ℝ) : ℂ) * ((w - c) / (r : ℂ))
    have hz₁_lt : ‖z₁‖ < 1 := by
      dsimp only [z₁]
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr.le]
      have hdiv : ‖w - c‖ / r ≤ 1 := (div_le_one hr).mpr hw
      nlinarith
    set η : ℝ := min ((1 - ‖z₁‖) / 4) (ε / (4 * r))
    have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
    obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show z₁.re - η < z₁.re + η by linarith)
    obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show z₁.im - η < z₁.im + η by linarith)
    set qz : ℂ := ((qx : ℝ) : ℂ) + ((qy : ℝ) : ℂ) * Complex.I
    have hqz_dist : ‖qz - z₁‖ ≤ 2 * η := by
      have hre : |(qz - z₁).re| ≤ η := by
        simp only [qz, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
        rw [abs_le]
        constructor <;> linarith
      have him : |(qz - z₁).im| ≤ η := by
        simp only [qz, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add]
        rw [abs_le]
        constructor <;> linarith
      calc
        ‖qz - z₁‖ ≤ |(qz - z₁).re| + |(qz - z₁).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ η + η := add_le_add hre him
        _ = 2 * η := by ring
    have hqz_lt : ‖qz‖ < 1 := by
      have h1 : ‖qz‖ ≤ ‖z₁‖ + ‖qz - z₁‖ := by
        calc
          ‖qz‖ = ‖z₁ + (qz - z₁)‖ := by ring_nf
          _ ≤ ‖z₁‖ + ‖qz - z₁‖ := norm_add_le _ _
      have h2 : η ≤ (1 - ‖z₁‖) / 4 := min_le_left _ _
      linarith
    refine ⟨c + (r : ℂ) * qz, hrat (qx, qy) hqz_lt, ?_⟩
    rw [dist_eq_norm]
    have hsplit : w - (c + (r : ℂ) * qz) =
        ((t : ℂ) * (w - c)) + (r : ℂ) * (z₁ - qz) := by
      dsimp only [z₁]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      push_cast
      field_simp [hr0]
      ring
    rw [hsplit]
    have hnorm1 : ‖(t : ℂ) * (w - c)‖ ≤ ε / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have htle : t ≤ ε / (4 * r) := min_le_right _ _
      calc
        t * ‖w - c‖ ≤ (ε / (4 * r)) * r := mul_le_mul htle hw (norm_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [hr.ne']
    have hnorm2 : ‖(r : ℂ) * (z₁ - qz)‖ ≤ ε / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_sub_rev]
      have hηle : η ≤ ε / (4 * r) := min_le_right _ _
      calc
        r * ‖qz - z₁‖ ≤ r * (2 * η) := mul_le_mul_of_nonneg_left hqz_dist hr.le
        _ ≤ r * (2 * (ε / (4 * r))) := by nlinarith
        _ = ε / 2 := by field_simp [hr.ne']; ring
    calc
      ‖(t : ℂ) * (w - c) + (r : ℂ) * (z₁ - qz)‖
        ≤ ‖(t : ℂ) * (w - c)‖ + ‖(r : ℂ) * (z₁ - qz)‖ := norm_add_le _ _
      _ ≤ ε / 4 + ε / 2 := add_le_add hnorm1 hnorm2
      _ < ε := by linarith

private lemma subset_closedBall_iff_vol_zero {S : Set ℂ} (hC : Convex ℝ S) (c : ℂ)
    {r R : ℝ} (hr : 0 < r) (hball : Metric.closedBall c r ⊆ S) :
    S ⊆ Metric.closedBall c R ↔ volume (S \ Metric.closedBall c R) = 0 := by
  constructor
  · intro hsub
    have hemp : S \ Metric.closedBall c R = ∅ := Set.diff_eq_empty.mpr hsub
    rw [hemp, measure_empty]
  · intro hzero z hz
    by_contra hnot
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
    set d : ℝ := ‖z - c‖
    have hgap : 0 < d - R := sub_pos.mpr hnot
    set s : ℝ := min (1 / 2) ((d - R) / (2 * (d + r)))
    have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
    have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set center : ℂ := s • c + (1 - s) • z
    have hball_sub : Metric.ball center (s * r) ⊆ S \ Metric.closedBall c R := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      constructor
      · set y : ℂ := c + (s⁻¹ : ℝ) • (w - center)
        have hy_ball : y ∈ Metric.closedBall c r := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have h1 : y - c = (s⁻¹ : ℝ) • (w - center) := by dsimp only [y]; ring
          rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
          have := mul_le_mul_of_nonneg_left hw.le (inv_nonneg.mpr hs_pos.le)
          rwa [inv_mul_cancel_left₀ hs_pos.ne'] at this
        have hw_comb : w = s • y + (1 - s) • z := by
          dsimp only [y, center]
          rw [smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
          abel
        rw [hw_comb]
        exact hC (hball hy_ball) hz hs_pos.le (by linarith) (by ring)
      · rw [Metric.mem_closedBall, dist_eq_norm, not_le]
        have hcenter_sub : center - c = (1 - s) • (z - c) := by
          dsimp only [center]
          simp only [Complex.real_smul]
          push_cast
          ring
        have hcenter_norm : ‖center - c‖ = (1 - s) * d := by
          rw [hcenter_sub, norm_smul, Real.norm_of_nonneg (by linarith)]
        have htri : ‖center - c‖ ≤ ‖w - c‖ + ‖w - center‖ := by
          calc
            ‖center - c‖ = ‖(w - c) - (w - center)‖ := by ring_nf
            _ ≤ ‖w - c‖ + ‖w - center‖ := norm_sub_le _ _
        have hsle : s ≤ (d - R) / (2 * (d + r)) := min_le_right _ _
        have hmul : s * (d + r) ≤ (d - R) / 2 := by
          have hdr : 0 < d + r := by positivity
          have h1 := mul_le_mul_of_nonneg_right hsle hdr.le
          have h2 : (d - R) / (2 * (d + r)) * (d + r) = (d - R) / 2 := by
            field_simp [hdr.ne']
          linarith
        linarith
    have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball center (s * r)) := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (mul_pos hs_pos hr)).ne')
        (ENNReal.coe_ne_zero.mpr NNReal.pi_pos.ne')
    have hle : volume (Metric.ball center (s * r)) ≤ volume (S \ Metric.closedBall c R) :=
      measure_mono hball_sub
    rw [hzero] at hle
    exact not_lt_of_ge hle hvol_pos

private lemma nearDiskCond_iff_countable {S : Set ℂ} (hK : IsCompact S) (hC : Convex ℝ S)
    {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    NearDiskCond S r₀ δ ↔
      ∀ n : ℕ, ∃ q : ℚ,
        r₀ - 1 / ((n : ℝ) + 1) ≤ (q : ℝ) ∧
        0 < (q : ℝ) ∧
        Metric.closedBall (centroid S) (q : ℝ) ⊆ S ∧
        S ⊆ Metric.closedBall (centroid S) ((q : ℝ) * (1 + δ) + 1 / ((n : ℝ) + 1)) := by
  constructor
  · rintro ⟨r, hr_ge, _, _, hr_pos, hball, hsub⟩ n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set η : ℝ := min (r / 2) (1 / (((n : ℝ) + 1) * (1 + δ)))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show r - η < r by linarith)
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · have hηle : η ≤ 1 / ((n : ℝ) + 1) := by
        calc
          η ≤ 1 / (((n : ℝ) + 1) * (1 + δ)) := min_le_right _ _
          _ ≤ 1 / ((n : ℝ) + 1) := by
            apply one_div_le_one_div_of_le hn
            nlinarith
      linarith
    · have hηle : η ≤ r / 2 := min_le_left _ _
      linarith
    · exact (Metric.closedBall_subset_closedBall hq2.le).trans hball
    · refine hsub.trans (Metric.closedBall_subset_closedBall ?_)
      have hηle : η ≤ 1 / (((n : ℝ) + 1) * (1 + δ)) := min_le_right _ _
      have hprod : η * (1 + δ) ≤ 1 / ((n : ℝ) + 1) := by
        have h1 := mul_le_mul_of_nonneg_right hηle (by linarith : 0 ≤ 1 + δ)
        have h2 : 1 / (((n : ℝ) + 1) * (1 + δ)) * (1 + δ) = 1 / ((n : ℝ) + 1) := by
          have h1δ : (1 : ℝ) + δ ≠ 0 := by linarith
          field_simp [hn.ne', h1δ]
        linarith
      nlinarith
  · intro hall
    choose q hq_ge hq_pos hq_ball hq_sub using hall
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (centroid S)
    have hq_le : ∀ n, (q n : ℝ) ≤ max M 0 := fun n => by
      have hmem : centroid S + ((q n : ℝ) : ℂ) ∈ Metric.closedBall (centroid S) (q n : ℝ) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp [abs_of_nonneg (hq_pos n).le]
      have hM' := hM (hq_ball n hmem)
      rw [Metric.mem_closedBall, dist_eq_norm] at hM'
      simp only [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (hq_pos n).le] at hM'
      exact hM'.trans (le_max_left _ _)
    have hcompact : IsCompact (Set.Icc (0 : ℝ) (max M 0)) := isCompact_Icc
    obtain ⟨r, hr_mem, φ, hφ_mono, hφ_lim⟩ :=
      hcompact.tendsto_subseq (fun n => ⟨(hq_pos n).le, hq_le n⟩)
    have hr_ge : r₀ ≤ r := by
      have hlim_lo : Filter.Tendsto (fun n : ℕ => r₀ - 1 / ((φ n : ℝ) + 1))
          Filter.atTop (nhds r₀) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1))
            Filter.atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.sub h1
      exact le_of_tendsto_of_tendsto hlim_lo hφ_lim (Filter.Eventually.of_forall fun n => hq_ge (φ n))
    have hr_pos : 0 < r := lt_of_lt_of_le hr₀ hr_ge
    refine ⟨r, hr_ge, hK, hC, hr_pos, ?_, ?_⟩
    · intro w hw
      rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      set t : ℝ := min (1 / 2) (ε / (2 * r))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      set w' : ℂ := centroid S + ((1 - t : ℝ) : ℂ) * (w - centroid S)
      have hw'_lt : ‖w' - centroid S‖ < r := by
        have h1 : w' - centroid S = ((1 - t : ℝ) : ℂ) * (w - centroid S) := by
          dsimp only [w']; ring
        have ht_le : t ≤ 1 / 2 := min_le_left _ _
        have hnorm : 0 ≤ ‖w - centroid S‖ := norm_nonneg _
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        nlinarith
      have hev : ∀ᶠ n in Filter.atTop, ‖w' - centroid S‖ < (q (φ n) : ℝ) :=
        hφ_lim.eventually (eventually_gt_nhds hw'_lt)
      obtain ⟨n, hn⟩ := hev.exists
      refine ⟨w', hq_ball (φ n) (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hn.le), ?_⟩
      rw [dist_eq_norm]
      have hdiff : w - w' = (t : ℂ) * (w - centroid S) := by
        dsimp only [w']
        push_cast
        ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have htle : t ≤ ε / (2 * r) := min_le_right _ _
      calc
        t * ‖w - centroid S‖ ≤ (ε / (2 * r)) * r :=
          mul_le_mul htle hw (norm_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hr_pos.ne']
        _ < ε := by linarith
    · intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hlim_hi : Filter.Tendsto
          (fun n : ℕ => (q (φ n) : ℝ) * (1 + δ) + 1 / ((φ n : ℝ) + 1))
          Filter.atTop (nhds (r * (1 + δ))) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1))
            Filter.atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
        simpa using (hφ_lim.mul tendsto_const_nhds).add h1
      refine ge_of_tendsto hlim_hi (Filter.Eventually.of_forall fun n => ?_)
      have hmem := hq_sub (φ n) hz
      rwa [Metric.mem_closedBall, dist_eq_norm] at hmem

private lemma measurableSet_nearDisk_regionFin {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (k : ℕ) {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    MeasurableSet {u : Fin k → ℝ | NearDiskCond (regionFin R k u) r₀ δ} := by
  obtain ⟨hE, _, hcent⟩ := measurable_regionFin_graph hK k
  have heq : {u : Fin k → ℝ | NearDiskCond (regionFin R k u) r₀ δ} =
      ⋂ n : ℕ, ⋃ q : ℚ,
        {u | r₀ - 1 / ((n : ℝ) + 1) ≤ (q : ℝ) ∧ 0 < (q : ℝ)} ∩
        {u | Metric.closedBall (centroid (regionFin R k u)) (q : ℝ) ⊆ regionFin R k u} ∩
        {u | volume (regionFin R k u \
          Metric.closedBall (centroid (regionFin R k u))
            ((q : ℝ) * (1 + δ) + 1 / ((n : ℝ) + 1))) = 0} := by
    ext u
    have hKu : IsCompact (regionFin R k u) := isCompact_region hK _ k
    have hCu : Convex ℝ (regionFin R k u) := convex_region hC _ k
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_inter_iff]
    rw [nearDiskCond_iff_countable hKu hCu hr₀ hδ]
    refine forall_congr' fun n => exists_congr fun q => ?_
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
      exact (subset_closedBall_iff_vol_zero hCu _ h2 h3).mp h4
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨h1, h2, h3, ?_⟩
      exact (subset_closedBall_iff_vol_zero hCu _ h2 h3).mpr h4
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  by_cases hq : r₀ - 1 / ((n : ℝ) + 1) ≤ (q : ℝ) ∧ 0 < (q : ℝ)
  · have huniv : {u : Fin k → ℝ | r₀ - 1 / ((n : ℝ) + 1) ≤ (q : ℝ) ∧ 0 < (q : ℝ)} = Set.univ := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact hq
    rw [huniv]
    refine (MeasurableSet.univ.inter ?_).inter ?_
    · have hball_eq :
          {u : Fin k → ℝ | Metric.closedBall (centroid (regionFin R k u)) (q : ℝ) ⊆
            regionFin R k u} =
          ⋂ p : ℚ × ℚ, {u | ‖((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I‖ < 1 →
            centroid (regionFin R k u) + ((q : ℝ) : ℂ) *
              (((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I) ∈ regionFin R k u} := by
        ext u
        have hKu : IsCompact (regionFin R k u) := isCompact_region hK _ k
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact closedBall_subset_iff_rat hKu.isClosed _ hq.2
      rw [hball_eq]
      refine MeasurableSet.iInter fun p => ?_
      by_cases hp : ‖((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I‖ < 1
      · simp only [hp, true_implies]
        exact hE.preimage (measurable_id.prodMk (hcent.add measurable_const))
      · simp only [hp, false_implies]
        exact MeasurableSet.univ
    · set R_hi : ℝ := (q : ℝ) * (1 + δ) + 1 / ((n : ℝ) + 1)
      have hdiff_E : MeasurableSet
          {p : (Fin k → ℝ) × ℂ | p.2 ∈ regionFin R k p.1 ∧
            p.2 ∉ Metric.closedBall (centroid (regionFin R k p.1)) R_hi} := by
        have hball_meas : MeasurableSet
            {p : (Fin k → ℝ) × ℂ |
              dist p.2 (centroid (regionFin R k p.1)) ≤ R_hi} :=
          measurableSet_le (measurable_snd.dist (hcent.comp measurable_fst)) measurable_const
        exact hE.inter hball_meas.compl
      have hvol_diff : Measurable (fun u : Fin k → ℝ =>
          volume (regionFin R k u \ Metric.closedBall (centroid (regionFin R k u)) R_hi)) :=
        measurable_measure_prodMk_left hdiff_E
      exact measurableSet_eq_fun hvol_diff measurable_const
  · have hemp : {u : Fin k → ℝ | r₀ - 1 / ((n : ℝ) + 1) ≤ (q : ℝ) ∧ 0 < (q : ℝ)} = ∅ := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact hq
    rw [hemp, Set.empty_inter, Set.empty_inter]
    exact MeasurableSet.empty

private lemma angleStream_preimage_range (k : ℕ) {B : Set (Fin k → ℝ)} (hB : MeasurableSet B) :
    angleStream {θ | (fun i : Fin k => θ i.1) ∈ B} =
      (Measure.pi fun _ : Fin k => angleLaw) B := by
  let e : Fin k ≃ ↥(Finset.range k) :=
    { toFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun j => ⟨j.1, Finset.mem_range.mp j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmap1 : Measure.map (Finset.range k).restrict angleStream =
      Measure.pi (fun _ : ↥(Finset.range k) => angleLaw) :=
    Measure.infinitePi_map_restrict (μ := fun _ : ℕ => angleLaw) (I := Finset.range k)
  have hmp2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm)
      (Measure.pi fun _ : ↥(Finset.range k) => angleLaw)
      (Measure.pi fun _ : Fin k => angleLaw) :=
    measurePreserving_piCongrLeft (fun _ : Fin k => angleLaw) e.symm
  have hcomp : Measure.map (fun θ : ℕ → ℝ => (fun i : Fin k => θ i.1)) angleStream =
      Measure.pi (fun _ : Fin k => angleLaw) := by
    have hfn : (fun θ : ℕ → ℝ => (fun i : Fin k => θ i.1)) =
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm) ∘ (Finset.range k).restrict := by
      ext θ i
      rfl
    rw [hfn, ← Measure.map_map hmp2.measurable (Finset.measurable_restrict _), hmap1, hmp2.map_eq]
  have hmeas : Measurable (fun θ : ℕ → ℝ => (fun i : Fin k => θ i.1)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.1
  rw [← hcomp, Measure.map_apply hmeas hB]
  rfl

end OMA.P_mo_265431_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_265431_R1_H4_R1.H2 := by
  open OMA.S_mo_265431 OMA.P_mo_265431_R1_H4_R1_H2 MeasureTheory in
  intro R hK hC _ m N r₁ δ₁ r₂ δ₂ q hr₁ hδ₁ hr₂ hδ₂ hbound
  let B₁ : Set (Fin m → ℝ) := {u | NearDiskCond (regionFin R m u) r₁ δ₁}
  let B₂ : Set (Fin (m + N) → ℝ) := {w | NearDiskCond (regionFin R (m + N) w) r₂ δ₂}
  have hB₁ : MeasurableSet B₁ := measurableSet_nearDisk_regionFin hK hC m hr₁ hδ₁
  have hB₂ : MeasurableSet B₂ := measurableSet_nearDisk_regionFin hK hC (m + N) hr₂ hδ₂
  let combine : (Fin m → ℝ) × (Fin N → ℝ) → (Fin (m + N) → ℝ) := fun p i =>
    if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - m, by omega⟩
  have hcomb_meas : Measurable combine := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i.1 < m
    · simp only [combine, dif_pos h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [combine, dif_neg h]
      exact (measurable_pi_apply _).comp measurable_snd
  let E : Set ((Fin m → ℝ) × (Fin N → ℝ)) :=
    (Prod.fst ⁻¹' B₁) ∩ (combine ⁻¹' B₂)ᶜ
  have hE_meas : MeasurableSet E :=
    (hB₁.preimage measurable_fst).inter (hB₂.preimage hcomb_meas).compl
  let splitEquiv : (Fin (m + N) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin N → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)
  have hmp_split : MeasurePreserving splitEquiv
      (Measure.pi fun _ : Fin (m + N) => angleLaw)
      ((Measure.pi fun _ : Fin m => angleLaw).prod (Measure.pi fun _ : Fin N => angleLaw)) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finSumFinEquiv).symm
        (Measure.pi fun _ : Fin (m + N) => angleLaw)
        (Measure.pi fun _ : Fin m ⊕ Fin N => angleLaw) :=
      (measurePreserving_piCongrLeft (fun _ : Fin (m + N) => angleLaw) finSumFinEquiv).symm
    have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)
        (Measure.pi fun _ : Fin m ⊕ Fin N => angleLaw)
        ((Measure.pi fun _ : Fin m => angleLaw).prod (Measure.pi fun _ : Fin N => angleLaw)) :=
      measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin N => angleLaw)
    exact h2.comp h1
  have hcomb_split : ∀ w : Fin (m + N) → ℝ, combine (splitEquiv w) = w := by
    intro w
    ext i
    dsimp only [combine]
    by_cases h : i.1 < m
    · rw [dif_pos h]
      change w (finSumFinEquiv (Sum.inl ⟨i.1, h⟩)) = w i
      congr 1
    · rw [dif_neg h]
      change w (finSumFinEquiv (Sum.inr ⟨i.1 - m, by omega⟩)) = w i
      congr 1
      rw [finSumFinEquiv_apply_right]
      ext
      dsimp [Fin.natAdd]
      omega
  have htarget_eq :
      {θ : ℕ → ℝ |
        (∃ r : ℝ, r₁ ≤ r ∧ IsCompact (region R θ m) ∧ Convex ℝ (region R θ m) ∧ 0 < r ∧
          Metric.closedBall (centroid (region R θ m)) r ⊆ region R θ m ∧
          region R θ m ⊆ Metric.closedBall (centroid (region R θ m)) (r * (1 + δ₁))) ∧
        ¬ (∃ r' : ℝ, r₂ ≤ r' ∧
          IsCompact (region R θ (m + N)) ∧ Convex ℝ (region R θ (m + N)) ∧ 0 < r' ∧
          Metric.closedBall (centroid (region R θ (m + N))) r' ⊆ region R θ (m + N) ∧
          region R θ (m + N) ⊆
            Metric.closedBall (centroid (region R θ (m + N))) (r' * (1 + δ₂)))} =
      {θ : ℕ → ℝ | (fun i : Fin (m + N) => θ i.1) ∈ splitEquiv ⁻¹' E} := by
    ext θ
    simp only [Set.mem_setOf_eq, Set.mem_preimage, E, Set.mem_inter_iff, Set.mem_compl_iff,
      B₁, B₂, NearDiskCond]
    rw [hcomb_split]
    have hfst : (splitEquiv fun i : Fin (m + N) => θ i.1).1 = fun i : Fin m => θ i.1 := by
      ext i
      change θ (finSumFinEquiv (Sum.inl i)).1 = θ i.1
      rw [finSumFinEquiv_apply_left]
      rfl
    rw [hfst, ← region_eq_regionFin R θ m, ← region_eq_regionFin R θ (m + N)]
  rw [htarget_eq, angleStream_preimage_range (m + N) (hE_meas.preimage splitEquiv.measurable)]
  rw [hmp_split.measure_preimage hE_meas.nullMeasurableSet]
  rw [Measure.prod_apply hE_meas]
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin m => angleLaw) := by infer_instance
  calc
    ∫⁻ u, (Measure.pi fun _ : Fin N => angleLaw) (Prod.mk u ⁻¹' E)
        ∂(Measure.pi fun _ : Fin m => angleLaw)
      ≤ ∫⁻ _, q ∂(Measure.pi fun _ : Fin m => angleLaw) := by
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ B₁
        · set S := regionFin R m u
          have hKS : IsCompact S := isCompact_region hK _ m
          have hCS : Convex ℝ S := convex_region hC _ m
          have hslice : Prod.mk u ⁻¹' E =
              {v : Fin N → ℝ | ¬ NearDiskCond (regionFin S N v) r₂ δ₂} := by
            ext v
            simp only [Set.mem_preimage, E, Set.mem_inter_iff, Set.mem_compl_iff, hu, true_and,
              B₂, Set.mem_setOf_eq]
            have hreg : regionFin R (m + N) (combine (u, v)) = regionFin S N v := by
              dsimp only [regionFin, S]
              rw [region_add]
              have h1 : region R (fun j => if h : j < m + N then combine (u, v) ⟨j, h⟩ else 0) m =
                  region R (fun j => if h : j < m then u ⟨j, h⟩ else 0) m := by
                apply region_congr_lt
                intro j hj
                have hj' : j < m + N := by omega
                simp [combine, hj, hj']
              rw [h1]
              apply region_congr_lt
              intro j hj
              have hjm : m + j < m + N := by omega
              have hnot : ¬ m + j < m := by omega
              simp [combine, hj, hjm, hnot]
            rw [hreg]
          rw [hslice]
          have hmeas_v : MeasurableSet {v : Fin N → ℝ | ¬ NearDiskCond (regionFin S N v) r₂ δ₂} :=
            (measurableSet_nearDisk_regionFin hKS hCS N hr₂ hδ₂).compl
          rw [← angleStream_preimage_range N hmeas_v]
          have heq_φ : {φ : ℕ → ℝ | (fun i : Fin N => φ i.1) ∈
              {v : Fin N → ℝ | ¬ NearDiskCond (regionFin S N v) r₂ δ₂}} =
              {φ : ℕ → ℝ | ¬ NearDiskCond (region S φ N) r₂ δ₂} := by
            ext φ
            simp only [Set.mem_setOf_eq, ← region_eq_regionFin S φ N]
          rw [heq_φ]
          exact hbound S hu
        · have hemp : Prod.mk u ⁻¹' E = ∅ := by
            ext v
            simp [E, hu]
          rw [hemp, measure_empty]
          exact bot_le
    _ = q := by
        rw [lintegral_const, measure_univ, mul_one]
