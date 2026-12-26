import OMAReductions.R_mo_265431_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `OMA.R_mo_265431_R1_H4_R1.H3` to Uniform Inner-Radius Stability and Positive-Probability Rounding

Decomposes finite-horizon block rounding into two independent modular steps:
- `H1`: Uniform deterministic inner-radius stability: every unit centroid-centered `δ`-near-disk
  preserves an inner closed ball of radius `1 - K * δ` around its centroid at every step `n`.
- `H2`: Uniform finite-horizon positive-probability rounding: for every `η > 0`, there is a
  fixed horizon `L ≥ 1` and a positive-measure measurable set `G` of `L`-angle prefixes that
  rounds every centroid-centered body sandwiched between `closedBall 0 1` and `closedBall 0 2`
  into an `η`-near-disk.
-/

namespace OMA.R_mo_265431_R1_H4_R1_H3_R1

open OMA.S_mo_265431 MeasureTheory Filter Topology
open scoped ENNReal Pointwise

private instance : IsProbabilityMeasure angleStream := by
  unfold angleStream
  infer_instance

private def affine (c : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  c + (s : ℂ) * z

private lemma continuous_affine (c : ℂ) (s : ℝ) : Continuous (affine c s) := by
  unfold affine
  fun_prop

private lemma continuous_rotateAbout (c : ℂ) (α : ℝ) : Continuous (rotateAbout c α) := by
  unfold rotateAbout
  fun_prop

private lemma convex_affine_image {S : Set ℂ} (hC : Convex ℝ S) (c : ℂ) (s : ℝ) :
    Convex ℝ (affine c s '' S) := by
  let F : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => (s : ℂ) * z
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun a x => by
        simp only [Complex.real_smul, RingHom.id_apply]
        ring }
  have hC1 : Convex ℝ (F '' S) := hC.linear_image F
  have hC2 : Convex ℝ ((fun w => c + w) '' (F '' S)) := hC1.translate c
  convert hC2 using 1
  ext w
  simp only [affine, F, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(s : ℂ) * z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩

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
    exact ⟨Complex.exp ((α : ℂ) * Complex.I) * z, ⟨z, hz, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by ring⟩

private lemma isCompact_region {R : Set ℂ} (hK : IsCompact R) (θ : ℕ → ℝ) :
    ∀ n : ℕ, IsCompact (region R θ n)
  | 0 => hK
  | n + 1 => by
    have ih := isCompact_region hK θ n
    dsimp [region]
    split_ifs
    · exact ih.inter (ih.image (continuous_rotateAbout _ _))
    · exact isCompact_empty

private lemma convex_region {R : Set ℂ} (hC : Convex ℝ R) (θ : ℕ → ℝ) :
    ∀ n : ℕ, Convex ℝ (region R θ n)
  | 0 => hC
  | n + 1 => by
    have ih := convex_region hC θ n
    dsimp [region]
    split_ifs
    · exact ih.inter (convex_rotateAbout_image ih _ _)
    · exact convex_empty

private lemma region_antitone (R : Set ℂ) (θ : ℕ → ℝ) : Antitone (region R θ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  dsimp [region]
  split_ifs
  · exact Set.inter_subset_left
  · exact Set.empty_subset _

private lemma region_add (R : Set ℂ) (θ : ℕ → ℝ) (m : ℕ) :
    ∀ k : ℕ, region R θ (m + k) = region (region R θ m) (fun j => θ (m + j)) k
  | 0 => rfl
  | k + 1 => by
    have ih := region_add R θ m k
    show region R θ ((m + k) + 1) = _
    dsimp only [region]
    rw [ih]

private lemma image_closedBall_affine (c a : ℂ) {s r : ℝ} (hs : 0 < s) :
    affine c s '' Metric.closedBall a r = Metric.closedBall (c + (s : ℂ) * a) (s * r) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hsub : affine c s z - (c + (s : ℂ) * a) = (s : ℂ) * (z - a) := by
      unfold affine; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hz hs.le
  · intro hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    refine ⟨(s⁻¹ : ℂ) * (w - c), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : (s⁻¹ : ℂ) * (w - c) - a = (s⁻¹ : ℂ) * (w - (c + (s : ℂ) * a)) := by
        field_simp [hs0]; ring
      rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have h1 := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hs.le)
      rwa [inv_mul_cancel_left₀ hs.ne'] at h1
    · unfold affine
      field_simp [hs0]; ring

private lemma affine_injective (c : ℂ) {s : ℝ} (hs : 0 < s) :
    Function.Injective (affine c s) := by
  intro z₁ z₂ h
  dsimp [affine] at h
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  exact mul_left_cancel₀ hs0 (add_left_cancel h)

private lemma volume_affine_image (c : ℂ) {s : ℝ} (hs : 0 < s) (S : Set ℂ) :
    volume (affine c s '' S) = ENNReal.ofReal (s ^ 2) * volume S := by
  have himg : affine c s '' S = (fun z => c + z) '' (s • S) := by
    ext w
    simp only [affine, Set.mem_image, Set.mem_smul_set, Complex.real_smul]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(s : ℂ) * z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [himg, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_smul_of_nonneg (μ := volume) hs.le, Complex.finrank_real_complex]

private lemma restrict_affine_image (c : ℂ) {s : ℝ} (hs : 0 < s) (S : Set ℂ) :
    volume.restrict (affine c s '' S) =
      ENNReal.ofReal (s ^ 2) • Measure.map (affine c s) (volume.restrict S) := by
  ext t ht
  have hmeas : Measurable (affine c s) := (continuous_affine c s).measurable
  rw [Measure.restrict_apply ht, Measure.smul_apply, Measure.map_apply hmeas ht,
    Measure.restrict_apply (hmeas ht), smul_eq_mul]
  have hinter : t ∩ affine c s '' S = affine c s '' (affine c s ⁻¹' t ∩ S) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨hw, z, hz, rfl⟩
      exact ⟨z, ⟨hw, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨hz1, z, hz2, rfl⟩
  rw [hinter, volume_affine_image c hs]

private lemma centroid_affine_image (c : ℂ) {s : ℝ} (hs : 0 < s) {S : Set ℂ}
    (hK : IsCompact S) (hpos : 0 < volume S) :
    centroid (affine c s '' S) = c + (s : ℂ) * centroid S := by
  have hfin : volume S < ∞ := hK.measure_lt_top
  have hint : IntegrableOn (fun z : ℂ => z) S volume :=
    continuous_id.continuousOn.integrableOn_compact hK
  have hmeas : Measurable (affine c s) := (continuous_affine c s).measurable
  have hvol_pos_r : 0 < (volume S).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hs2_nonneg : 0 ≤ s ^ 2 := sq_nonneg s
  have hvol_eq : (volume (affine c s '' S)).toReal = s ^ 2 * (volume S).toReal := by
    rw [volume_affine_image c hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs2_nonneg]
  have hint_eq : ∫ z in affine c s '' S, z ∂volume =
      (s ^ 2) • ((volume S).toReal • c + (s : ℂ) * ∫ z in S, z ∂volume) := by
    rw [restrict_affine_image c hs, integral_smul_measure,
      ENNReal.toReal_ofReal hs2_nonneg,
      integral_map (f := fun z : ℂ => z) hmeas.aemeasurable continuous_id.aestronglyMeasurable]
    have hadd : ∫ z in S, affine c s z ∂volume =
        (volume S).toReal • c + (s : ℂ) * ∫ z in S, z ∂volume := by
      dsimp only [affine]
      rw [integral_add (continuousOn_const.integrableOn_compact hK) (hint.const_mul (s : ℂ)),
        setIntegral_const, integral_const_mul, Measure.real_def]
    simpa only [id_eq] using congrArg ((s ^ 2) • ·) hadd
  unfold centroid
  rw [hvol_eq, hint_eq]
  simp only [Complex.real_smul]
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hv0 : ((volume S).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvol_pos_r.ne'
  push_cast
  field_simp [hs0, hv0]

private lemma rotateAbout_affine (c a : ℂ) (s α : ℝ) (z : ℂ) :
    rotateAbout (affine c s a) α (affine c s z) = affine c s (rotateAbout a α z) := by
  unfold rotateAbout affine
  ring

private lemma region_affine_image (c : ℂ) {s : ℝ} (hs : 0 < s) {R : Set ℂ} (hK : IsCompact R)
    (θ : ℕ → ℝ) :
    ∀ n : ℕ, region (affine c s '' R) θ n = affine c s '' region R θ n
  | 0 => rfl
  | n + 1 => by
    have ih := region_affine_image c hs hK θ n
    have hKS : IsCompact (region R θ n) := isCompact_region hK θ n
    set S := region R θ n
    dsimp only [region]
    rw [ih]
    have hs2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (s ^ 2) :=
      ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs)
    have hs2_lt_top : ENNReal.ofReal (s ^ 2) < ∞ := ENNReal.ofReal_lt_top
    have hvol_iff :
        (0 < volume (affine c s '' S) ∧ volume (affine c s '' S) < ∞) ↔
          (0 < volume S ∧ volume S < ∞) := by
      rw [volume_affine_image c hs]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · by_contra hle
          have h0 : volume S = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hle)
          rw [h0, mul_zero] at h1
          exact lt_irrefl 0 h1
        · exact lt_top_iff_ne_top.mpr fun htop => by
            rw [htop, ENNReal.mul_top hs2_pos.ne'] at h2
            exact lt_irrefl ∞ h2
      · rintro ⟨h1, h2⟩
        exact ⟨ENNReal.mul_pos hs2_pos.ne' h1.ne', ENNReal.mul_lt_top hs2_lt_top h2⟩
    by_cases hcond : 0 < volume S ∧ volume S < ∞
    · rw [if_pos (hvol_iff.mpr hcond), if_pos hcond]
      have hcent : centroid (affine c s '' S) = affine c s (centroid S) :=
        centroid_affine_image c hs hKS hcond.1
      rw [hcent]
      have hrot_img :
          rotateAbout (affine c s (centroid S)) (θ n) '' (affine c s '' S) =
            affine c s '' (rotateAbout (centroid S) (θ n) '' S) := by
        ext w
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨rotateAbout (centroid S) (θ n) z, ⟨z, hz, rfl⟩,
            (rotateAbout_affine c (centroid S) s (θ n) z).symm⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact ⟨affine c s z, ⟨z, hz, rfl⟩, rotateAbout_affine c (centroid S) s (θ n) z⟩
      rw [hrot_img, ← Set.image_inter (affine_injective c hs)]
    · rw [if_neg (mt hvol_iff.mp hcond), if_neg hcond, Set.image_empty]

private lemma volume_pos_of_closedBall {S : Set ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall c r ⊆ S) : 0 < volume S :=
  lt_of_lt_of_le (Metric.measure_ball_pos volume c hr)
    (measure_mono (Metric.ball_subset_closedBall.trans hball))

private lemma closedBall_radius_le_of_subset {c : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hsub : Metric.closedBall c r₁ ⊆ Metric.closedBall c r₂) : r₁ ≤ r₂ := by
  have hmem : c + (r₁ : ℂ) ∈ Metric.closedBall c r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_real, Real.norm_of_nonneg hr₁]
  have h2 := hsub hmem
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
    Complex.norm_real, Real.norm_of_nonneg hr₁] at h2
  exact h2

private lemma norm_center_le_of_ball_subset {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (_hR : 0 ≤ R)
    (hsub : Metric.closedBall c r ⊆ Metric.closedBall (0 : ℂ) R) : ‖c‖ + r ≤ R := by
  by_cases hc : c = 0
  · subst hc
    simp only [norm_zero, zero_add]
    exact closedBall_radius_le_of_subset hr hsub
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let z : ℂ := c + ((r / ‖c‖ : ℝ) : ℂ) * c
    have hz_ball : z ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp [z]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hr hc_pos.le), div_mul_cancel₀ _ hc_pos.ne']
    have hz_out := hsub hz_ball
    rw [Metric.mem_closedBall, dist_zero_right] at hz_out
    have hz_eq : z = ((1 + r / ‖c‖ : ℝ) : ℂ) * c := by
      dsimp [z]
      push_cast
      ring
    rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hz_out
    have hmul : (1 + r / ‖c‖) * ‖c‖ = ‖c‖ + r := by
      field_simp [hc_pos.ne']
    linarith

private noncomputable def splitEquiv (m : ℕ) : (ℕ → ℝ) ≃ᵐ (Fin m → ℝ) × (ℕ → ℝ) where
  toFun θ := (fun i : Fin m => θ i.1, fun j : ℕ => θ (m + j))
  invFun p n := if h : n < m then p.1 ⟨n, h⟩ else p.2 (n - m)
  left_inv θ := by
    ext n
    by_cases h : n < m
    · simp [h]
    · simp [h, Nat.add_sub_of_le (not_lt.mp h)]
  right_inv p := by
    ext
    · simp
    · simp [show ¬ m + _ < m by omega]
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_lambda _ fun i => measurable_pi_apply i.1
    · exact measurable_pi_lambda _ fun j => measurable_pi_apply (m + j)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun n => ?_
    change Measurable fun p : (Fin m → ℝ) × (ℕ → ℝ) =>
      if h' : n < m then p.1 ⟨n, h'⟩ else p.2 (n - m)
    by_cases h : n < m
    · have heq : (fun p : (Fin m → ℝ) × (ℕ → ℝ) => if h' : n < m then p.1 ⟨n, h'⟩ else p.2 (n - m)) =
          fun p => p.1 ⟨n, h⟩ := by ext p; simp [h]
      rw [heq]
      exact (measurable_pi_apply (⟨n, h⟩ : Fin m)).comp measurable_fst
    · have heq : (fun p : (Fin m → ℝ) × (ℕ → ℝ) => if h' : n < m then p.1 ⟨n, h'⟩ else p.2 (n - m)) =
          fun p => p.2 (n - m) := by ext p; simp [h]
      rw [heq]
      exact (measurable_pi_apply (n - m)).comp measurable_snd

private lemma angleStream_eq_map_split (m : ℕ) :
    ((Measure.pi fun _ : Fin m => angleLaw).prod angleStream).map (splitEquiv m).symm =
      angleStream := by
  let ν₁ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => angleLaw)
  let ν₂ : Measure (ℕ → ℝ) := angleStream
  refine Measure.eq_infinitePi (μ := fun _ : ℕ => angleLaw) ?_
  intro s t ht
  rw [Measure.map_apply (splitEquiv m).symm.measurable
    (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  let s₁ : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.1 ∈ s)
  let s₂ : Finset ℕ := (s.filter (fun n => m ≤ n)).image (fun n => n - m)
  let A : Set (Fin m → ℝ) := Set.univ.pi fun i : Fin m => if i.1 ∈ s then t i.1 else Set.univ
  let B : Set (ℕ → ℝ) := (s₂ : Set ℕ).pi fun j : ℕ => t (m + j)
  have hpre : (splitEquiv m).symm ⁻¹' ((s : Set ℕ).pi t) = A ×ˢ B := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A, B,
      Set.mem_univ, forall_true_left, splitEquiv]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun j hj => ?_⟩
      · by_cases hi : i.1 ∈ s
        · simp only [hi, ↓reduceIte]; have := h i.1 hi; simpa [i.isLt] using this
        · simp [hi]
      · simp only [s₂, Finset.mem_image, Finset.mem_filter] at hj
        obtain ⟨n, ⟨hns, hmn⟩, rfl⟩ := hj
        have hmn' : m + (n - m) = n := Nat.add_sub_of_le hmn
        have h1 := h n hns
        have hlt : ¬ n < m := by omega
        rw [hmn']; simpa [hlt] using h1
    · rintro ⟨hx, hy⟩ n hns
      change (if h : n < m then x ⟨n, h⟩ else y (n - m)) ∈ t n
      by_cases hlt : n < m
      · rw [dif_pos hlt]; have h1 := hx ⟨n, hlt⟩; simpa [hns] using h1
      · rw [dif_neg hlt]
        have hmn : m ≤ n := by omega
        have hj : n - m ∈ s₂ := by
          simp only [s₂, Finset.mem_image, Finset.mem_filter]; exact ⟨n, ⟨hns, hmn⟩, rfl⟩
        have h2 := hy (n - m) hj
        rwa [Nat.add_sub_of_le hmn] at h2
  rw [hpre, Measure.prod_prod]
  have hν₁ : ν₁ A = ∏ i ∈ s.filter (fun n => n < m), angleLaw (t i) := by
    rw [Measure.pi_pi]
    have hsplit : (∏ i : Fin m, angleLaw (if i.1 ∈ s then t i.1 else Set.univ)) =
        ∏ i ∈ s₁, angleLaw (t i.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.1 ∈ s)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 ∈ s),
          angleLaw (if i.1 ∈ s then t i.1 else Set.univ) = ∏ i ∈ s₁, angleLaw (t i.1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [if_pos hi]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 ∈ s),
          angleLaw (if i.1 ∈ s then t i.1 else Set.univ) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [if_neg hi]; exact measure_univ
      rw [h1, h2, mul_one]
    rw [hsplit]
    refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨hi, i.isLt⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro n hn; simp only [Finset.mem_filter] at hn
      exact ⟨⟨n, hn.2⟩, by simp [s₁, hn.1], rfl⟩
    · intro _ _; rfl
  have hν₂ : ν₂ B = ∏ n ∈ s.filter (fun n => ¬ n < m), angleLaw (t n) := by
    rw [show ν₂ B = ∏ j ∈ s₂, angleLaw (t (m + j)) from
      Measure.infinitePi_pi _ (fun j _ => ht (m + j))]
    refine Finset.prod_bij (fun j _ => m + j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [s₂, Finset.mem_image, Finset.mem_filter] at hj
      obtain ⟨n, ⟨hns, hmn⟩, rfl⟩ := hj
      rw [Nat.add_sub_of_le hmn]; exact Finset.mem_filter.mpr ⟨hns, by omega⟩
    · intro j₁ _ j₂ _ heq; omega
    · intro n hn; simp only [Finset.mem_filter] at hn
      have hmn : m ≤ n := by omega
      refine ⟨n - m, ?_, Nat.add_sub_of_le hmn⟩
      simp only [s₂, Finset.mem_image, Finset.mem_filter]; exact ⟨n, ⟨hn.1, hmn⟩, rfl⟩
    · intro _ _; rfl
  rw [hν₁, hν₂, Finset.prod_filter_mul_prod_filter_not]

private lemma angleStream_blocks_measure (L : ℕ) {E : Set (Fin L → ℝ)} (hE : MeasurableSet E) :
    ∀ k : ℕ,
      angleStream {θ : ℕ → ℝ | ∀ j : Fin k, (fun i : Fin L => θ (j.1 * L + i.1)) ∈ E} =
        (Measure.pi (fun _ : Fin L => angleLaw) E) ^ k
  | 0 => by
    have huniv : {θ : ℕ → ℝ | ∀ j : Fin 0, (fun i : Fin L => θ (j.1 * L + i.1)) ∈ E} = Set.univ := by
      ext θ; simp
    rw [huniv, measure_univ, pow_zero]
  | k + 1 => by
    let Fk : Set (ℕ → ℝ) := {ψ : ℕ → ℝ | ∀ j : Fin k, (fun i : Fin L => ψ (j.1 * L + i.1)) ∈ E}
    have hFk_meas : MeasurableSet Fk := by
      have hEq : Fk = ⋂ j : Fin k, (fun ψ : ℕ → ℝ => fun i : Fin L => ψ (j.1 * L + i.1)) ⁻¹' E := by
        ext ψ; simp [Fk]
      rw [hEq]
      refine MeasurableSet.iInter fun j => hE.preimage ?_
      exact measurable_pi_lambda _ fun i => measurable_pi_apply (j.1 * L + i.1)
    have hset_eq :
        {θ : ℕ → ℝ | ∀ j : Fin (k + 1), (fun i : Fin L => θ (j.1 * L + i.1)) ∈ E} =
          splitEquiv L ⁻¹' (E ×ˢ Fk) := by
      ext θ
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Fk, splitEquiv,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      constructor
      · intro h
        refine ⟨?_, fun j => ?_⟩
        · simpa using h ⟨0, Nat.zero_lt_succ k⟩
        · have hj := h ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩
          have hidx : ∀ i : Fin L, (j.1 + 1) * L + i.1 = L + (j.1 * L + i.1) := fun i => by ring
          simpa [hidx] using hj
      · rintro ⟨h0, hk⟩ j
        cases j using Fin.cases with
        | zero => simpa using h0
        | succ j' =>
          have hj' := hk j'
          have hidx : ∀ i : Fin L, (j'.1 + 1) * L + i.1 = L + (j'.1 * L + i.1) := fun i => by ring
          simpa [hidx] using hj'
    rw [hset_eq, ← angleStream_eq_map_split L,
      Measure.map_apply (splitEquiv L).symm.measurable ((hE.prod hFk_meas).preimage (splitEquiv L).measurable)]
    have hpre : (splitEquiv L).symm ⁻¹' (splitEquiv L ⁻¹' (E ×ˢ Fk)) = E ×ˢ Fk := by
      ext p
      simp
    rw [hpre, Measure.prod_prod, angleStream_blocks_measure L hE k, pow_succ']

/-- Uniform deterministic inner-radius stability for unit centroid-centered `δ`-near-disks. -/
def H1 : Prop :=
  ∃ (δ₀ K : ℝ), 0 < δ₀ ∧ 1 ≤ K ∧
    ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
      ∀ R : Set ℂ, IsCompact R → Convex ℝ R →
        Metric.closedBall (0 : ℂ) 1 ⊆ R → R ⊆ Metric.closedBall (0 : ℂ) (1 + δ) →
        centroid R = 0 →
          ∀ (θ : ℕ → ℝ) (n : ℕ),
            Metric.closedBall (centroid (region R θ n)) (1 - K * δ) ⊆ region R θ n

/-- Uniform finite-horizon positive-probability rounding on bounded centroid-centered bodies. -/
def H2 : Prop :=
  ∀ (η : ℝ), 0 < η →
    ∃ (L : ℕ) (G : Set (Fin L → ℝ)),
      1 ≤ L ∧ MeasurableSet G ∧
      0 < Measure.pi (fun _ : Fin L => angleLaw) G ∧
      ∀ S : Set ℂ, IsCompact S → Convex ℝ S →
        Metric.closedBall (0 : ℂ) 1 ⊆ S → S ⊆ Metric.closedBall (0 : ℂ) 2 →
        centroid S = 0 →
          ∀ θ : ℕ → ℝ, (fun i : Fin L => θ i) ∈ G →
            ∃ r : ℝ, 0 < r ∧
              Metric.closedBall (centroid (region S θ L)) r ⊆ region S θ L ∧
              region S θ L ⊆ Metric.closedBall (centroid (region S θ L)) (r * (1 + η))

theorem main : H1 → H2 → OMA.R_mo_265431_R1_H4_R1.H3 := by
  intro h1 h2
  rcases h1 with ⟨δ₁, K, hδ₁, hK_ge1, hStab⟩
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK_ge1
  set δ₀ : ℝ := min δ₁ (1 / (8 * K))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (by positivity)
  have hδ₀_le_δ₁ : δ₀ ≤ δ₁ := min_le_left _ _
  have h8Kδ₀ : 8 * K * δ₀ ≤ 1 := by
    have hle : δ₀ ≤ 1 / (8 * K) := min_le_right _ _
    have h8K : 0 < 8 * K := by positivity
    exact (le_div_iff₀' h8K).mp hle
  refine ⟨δ₀, K + 1, hδ₀_pos, by linarith, ?_⟩
  intro δ hδ_pos hδ_le q hq_pos
  have hδ_le_δ₁ : δ ≤ δ₁ := hδ_le.trans hδ₀_le_δ₁
  have h8Kδ : 8 * K * δ ≤ 1 := by nlinarith
  set η : ℝ := min δ₀ (δ / (10 * K))
  have hη_pos : 0 < η := lt_min hδ₀_pos (by positivity)
  have hη_le_δ₀ : η ≤ δ₀ := min_le_left _ _
  have hη_le_δ₁ : η ≤ δ₁ := hη_le_δ₀.trans hδ₀_le_δ₁
  have h10Kη : 10 * K * η ≤ δ := by
    have hle : η ≤ δ / (10 * K) := min_le_right _ _
    have h10K : 0 < 10 * K := by positivity
    have h1 := (le_div_iff₀' h10K).mp hle
    linarith
  obtain ⟨L, G, hL_ge1, hG_meas, hG_pos, hRound⟩ := h2 η hη_pos
  let νL : Measure (Fin L → ℝ) := Measure.pi (fun _ : Fin L => angleLaw)
  haveI : IsProbabilityMeasure νL := by
    dsimp [νL]
    infer_instance
  have hGc_lt_one : νL Gᶜ < 1 := by
    have hsum : νL G + νL Gᶜ = 1 := by
      rw [← measure_union disjoint_compl_right hG_meas.compl, Set.union_compl_self, measure_univ]
    have hGc_ne_top : νL Gᶜ ≠ ∞ := measure_ne_top νL Gᶜ
    have hG_ne_top : νL G ≠ ∞ := measure_ne_top νL G
    have hlt : νL Gᶜ < νL G + νL Gᶜ := by
      have h0 : (0 : ℝ≥0∞) + νL Gᶜ < νL G + νL Gᶜ :=
        ENNReal.add_lt_add_right hGc_ne_top hG_pos
      simpa using h0
    rwa [hsum] at hlt
  have hpow_exists : ∃ k : ℕ, 1 ≤ k ∧ (νL Gᶜ) ^ k ≤ q := by
    by_cases hq_top : q = ∞
    · exact ⟨1, le_rfl, by simp [hq_top]⟩
    · have hq_real_pos : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
      set r_fail : ℝ := (νL Gᶜ).toReal
      have hr_nonneg : 0 ≤ r_fail := ENNReal.toReal_nonneg
      have hr_lt1 : r_fail < 1 := by
        have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hGc_lt_one
        simpa [r_fail] using this
      have htend : Tendsto (fun n : ℕ => r_fail ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
      have hev := (Metric.tendsto_atTop.mp htend) q.toReal hq_real_pos
      obtain ⟨k₀, hk₀⟩ := hev
      let k : ℕ := max 1 k₀
      have hk_ge1 : 1 ≤ k := le_max_left 1 k₀
      have hk_bound : r_fail ^ k < q.toReal := by
        have h1 := hk₀ k (le_max_right 1 k₀)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nonneg k)] at h1
        exact h1
      refine ⟨k, hk_ge1, ?_⟩
      have hpow_eq : (νL Gᶜ) ^ k = ENNReal.ofReal (r_fail ^ k) := by
        rw [ENNReal.ofReal_pow hr_nonneg, ENNReal.ofReal_toReal (measure_ne_top νL Gᶜ)]
      rw [hpow_eq, ← ENNReal.ofReal_toReal hq_top]
      exact ENNReal.ofReal_le_ofReal hk_bound.le
  obtain ⟨k, hk_ge1, hk_pow⟩ := hpow_exists
  let N : ℕ := k * L
  have hN_ge1 : 1 ≤ N := Nat.mul_pos hk_ge1 hL_ge1
  refine ⟨N, hN_ge1, ?_⟩
  intro R hKR hCR hballR hsubR hcentR
  let Bad : Set (ℕ → ℝ) :=
    {θ : ℕ → ℝ | ∀ j : Fin k, (fun i : Fin L => θ (j.1 * L + i.1)) ∈ Gᶜ}
  have hBad_meas : angleStream Bad ≤ q := by
    have heq := angleStream_blocks_measure L hG_meas.compl k
    exact heq.le.trans hk_pow
  refine (measure_mono ?_).trans hBad_meas
  intro θ hfail
  by_contra hnotBad
  apply hfail
  simp only [Bad, Set.mem_setOf_eq, not_forall, Set.mem_compl_iff, not_not] at hnotBad
  obtain ⟨j, hjG⟩ := hnotBad
  let m : ℕ := j.1 * L
  let Sm : Set ℂ := region R θ m
  have hKSm : IsCompact Sm := isCompact_region hKR θ m
  have hCSm : Convex ℝ Sm := convex_region hCR θ m
  have hSm_sub_R : Sm ⊆ R := region_antitone R θ (Nat.zero_le m)
  have hSm_out0 : Sm ⊆ Metric.closedBall (0 : ℂ) (1 + δ) := hSm_sub_R.trans hsubR
  have hSm_in : Metric.closedBall (centroid Sm) (1 - K * δ) ⊆ Sm :=
    hStab δ hδ_pos hδ_le_δ₁ R hKR hCR hballR hsubR hcentR θ m
  set sm : ℝ := 1 - K * δ
  have hsm_pos : 0 < sm := by dsimp [sm]; nlinarith
  have hcm_norm : ‖centroid Sm‖ ≤ (K + 1) * δ := by
    have h1 := norm_center_le_of_ball_subset hsm_pos.le (by linarith) (hSm_in.trans hSm_out0)
    dsimp [sm] at h1
    linarith
  have hSm_out : Sm ⊆ Metric.closedBall (centroid Sm) (2 * sm) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hz0 : ‖z‖ ≤ 1 + δ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hSm_out0 hz
    have htri : ‖z - centroid Sm‖ ≤ ‖z‖ + ‖centroid Sm‖ := norm_sub_le z (centroid Sm)
    dsimp [sm]
    nlinarith
  -- Rescale Sm to unit centroid-centered body S₀
  set cm : ℂ := centroid Sm
  set f₀ : ℂ → ℂ := affine (-(sm⁻¹ : ℂ) * cm) sm⁻¹
  set S₀ : Set ℂ := f₀ '' Sm
  have hsm0 : (sm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsm_pos.ne'
  have hSm_eq_aff : Sm = affine cm sm '' S₀ := by
    ext w
    simp only [S₀, f₀, affine, Set.mem_image]
    constructor
    · intro hw
      refine ⟨-(sm⁻¹ : ℂ) * cm + (sm⁻¹ : ℝ) * w, ⟨w, hw, rfl⟩, ?_⟩
      push_cast; field_simp [hsm0]; ring
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have heq : cm + (sm : ℂ) * (-(sm⁻¹ : ℂ) * cm + (sm⁻¹ : ℝ) * z) = z := by
        push_cast; field_simp [hsm0]; ring
      rwa [heq]
  have hKS₀ : IsCompact S₀ := hKSm.image (continuous_affine _ _)
  have hCS₀ : Convex ℝ S₀ := convex_affine_image hCSm _ _
  have hS₀_in : Metric.closedBall (0 : ℂ) 1 ⊆ S₀ := by
    intro z hz
    have hgz : affine cm sm z ∈ Metric.closedBall cm sm := by
      have hImg := image_closedBall_affine cm (0 : ℂ) hsm_pos (r := 1)
      simp only [mul_zero, add_zero, mul_one] at hImg
      rw [← hImg]
      exact ⟨z, hz, rfl⟩
    refine ⟨affine cm sm z, hSm_in hgz, ?_⟩
    dsimp [f₀, affine]
    push_cast; field_simp [hsm0]; ring
  have hS₀_out : S₀ ⊆ Metric.closedBall (0 : ℂ) 2 := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' := hSm_out hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw' ⊢
    have hsub : f₀ w - 0 = ((sm⁻¹ : ℝ) : ℂ) * (w - cm) := by
      dsimp [f₀, affine]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hsm_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left hw' (inv_nonneg.mpr hsm_pos.le)
    rw [← mul_assoc, mul_comm (sm⁻¹) 2, mul_assoc, inv_mul_cancel₀ hsm_pos.ne', mul_one] at hmul
    exact hmul
  have hS₀_vol_pos : 0 < volume S₀ := volume_pos_of_closedBall zero_lt_one hS₀_in
  have hS₀_cent : centroid S₀ = 0 := by
    have hc := centroid_affine_image cm hsm_pos hKS₀ hS₀_vol_pos
    rw [← hSm_eq_aff] at hc
    have h0 : (sm : ℂ) * centroid S₀ = 0 := by
      have : cm + (sm : ℂ) * centroid S₀ = cm := hc.symm
      linear_combination this
    exact (mul_eq_zero.mp h0).resolve_left hsm0
  -- Apply H2 to S₀ on block j
  let φ : ℕ → ℝ := fun t => θ (m + t)
  obtain ⟨r₀, hr₀_pos, hP_in, hP_out⟩ := hRound S₀ hKS₀ hCS₀ hS₀_in hS₀_out hS₀_cent φ hjG
  let P := region S₀ φ L
  have hKP : IsCompact P := isCompact_region hKS₀ φ L
  have hP_vol_pos : 0 < volume P := volume_pos_of_closedBall hr₀_pos hP_in
  let SmL : Set ℂ := region R θ (m + L)
  have hSmL_eq : SmL = affine cm sm '' P := by
    dsimp [SmL, P]
    rw [region_add R θ m L]
    change region Sm φ L = affine cm sm '' region S₀ φ L
    rw [hSm_eq_aff, region_affine_image cm hsm_pos hKS₀ φ L]
  have hSmL_cent : centroid SmL = cm + (sm : ℂ) * centroid P := by
    rw [hSmL_eq]
    exact centroid_affine_image cm hsm_pos hKP hP_vol_pos
  set r₁ : ℝ := sm * r₀
  have hr₁_pos : 0 < r₁ := mul_pos hsm_pos hr₀_pos
  have hSmL_in : Metric.closedBall (centroid SmL) r₁ ⊆ SmL := by
    rw [hSmL_cent, hSmL_eq, ← image_closedBall_affine cm (centroid P) hsm_pos]
    exact Set.image_mono hP_in
  have hSmL_out : SmL ⊆ Metric.closedBall (centroid SmL) (r₁ * (1 + η)) := by
    rw [hSmL_cent, hSmL_eq, mul_assoc, ← image_closedBall_affine cm (centroid P) hsm_pos]
    exact Set.image_mono hP_out
  -- Lower bound r₁ from H1 at step m + L
  have hSmL_stab : Metric.closedBall (centroid SmL) sm ⊆ SmL :=
    hStab δ hδ_pos hδ_le_δ₁ R hKR hCR hballR hsubR hcentR θ (m + L)
  have hr₁_lb : sm ≤ r₁ * (1 + η) :=
    closedBall_radius_le_of_subset hsm_pos.le (hSmL_stab.trans hSmL_out)
  -- Rescale SmL to unit η-near-disk S₁
  have hKSmL : IsCompact SmL := isCompact_region hKR θ (m + L)
  have hCSmL : Convex ℝ SmL := convex_region hCR θ (m + L)
  set c₁ : ℂ := centroid SmL
  set f₁ : ℂ → ℂ := affine (-(r₁⁻¹ : ℂ) * c₁) r₁⁻¹
  set S₁ : Set ℂ := f₁ '' SmL
  have hr₁0 : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁_pos.ne'
  have hSmL_eq_aff : SmL = affine c₁ r₁ '' S₁ := by
    ext w
    simp only [S₁, f₁, affine, Set.mem_image]
    constructor
    · intro hw
      refine ⟨-(r₁⁻¹ : ℂ) * c₁ + (r₁⁻¹ : ℝ) * w, ⟨w, hw, rfl⟩, ?_⟩
      push_cast; field_simp [hr₁0]; ring
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have heq : c₁ + (r₁ : ℂ) * (-(r₁⁻¹ : ℂ) * c₁ + (r₁⁻¹ : ℝ) * z) = z := by
        push_cast; field_simp [hr₁0]; ring
      rwa [heq]
  have hKS₁ : IsCompact S₁ := hKSmL.image (continuous_affine _ _)
  have hCS₁ : Convex ℝ S₁ := convex_affine_image hCSmL _ _
  have hS₁_in : Metric.closedBall (0 : ℂ) 1 ⊆ S₁ := by
    intro z hz
    have hgz : affine c₁ r₁ z ∈ Metric.closedBall c₁ r₁ := by
      have hImg := image_closedBall_affine c₁ (0 : ℂ) hr₁_pos (r := 1)
      simp only [mul_zero, add_zero, mul_one] at hImg
      rw [← hImg]
      exact ⟨z, hz, rfl⟩
    refine ⟨affine c₁ r₁ z, hSmL_in hgz, ?_⟩
    dsimp [f₁, affine]
    push_cast; field_simp [hr₁0]; ring
  have hS₁_out : S₁ ⊆ Metric.closedBall (0 : ℂ) (1 + η) := by
    rintro _ ⟨w, hw, rfl⟩
    have hw' := hSmL_out hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw' ⊢
    have hsub : f₁ w - 0 = ((r₁⁻¹ : ℝ) : ℂ) * (w - c₁) := by
      dsimp [f₁, affine]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr₁_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left hw' (inv_nonneg.mpr hr₁_pos.le)
    rwa [inv_mul_cancel_left₀ hr₁_pos.ne'] at hmul
  have hS₁_vol_pos : 0 < volume S₁ := volume_pos_of_closedBall zero_lt_one hS₁_in
  have hS₁_cent : centroid S₁ = 0 := by
    have hc := centroid_affine_image c₁ hr₁_pos hKS₁ hS₁_vol_pos
    rw [← hSmL_eq_aff] at hc
    have h0 : (r₁ : ℂ) * centroid S₁ = 0 := by
      have : c₁ + (r₁ : ℂ) * centroid S₁ = c₁ := hc.symm
      linear_combination this
    exact (mul_eq_zero.mp h0).resolve_left hr₁0
  -- Apply H1 to S₁ for the remaining t = N - (m + L) steps
  have hmL_le_N : m + L ≤ N := by
    have hj1 : j.1 + 1 ≤ k := j.isLt
    have hmul : (j.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L hj1
    dsimp [m, N]
    linarith
  let t : ℕ := N - (m + L)
  have hmLt : m + L + t = N := Nat.add_sub_of_le hmL_le_N
  let ψ : ℕ → ℝ := fun u => θ (m + L + u)
  let Q : Set ℂ := region S₁ ψ t
  have hKQ : IsCompact Q := isCompact_region hKS₁ ψ t
  have hQ_sub : Q ⊆ Metric.closedBall (0 : ℂ) (1 + η) :=
    (region_antitone S₁ ψ (Nat.zero_le t)).trans hS₁_out
  have hQ_in : Metric.closedBall (centroid Q) (1 - K * η) ⊆ Q :=
    hStab η hη_pos hη_le_δ₁ S₁ hKS₁ hCS₁ hS₁_in hS₁_out hS₁_cent ψ t
  have h1Kη_pos : 0 < 1 - K * η := by nlinarith
  have hcQ_norm : ‖centroid Q‖ ≤ (K + 1) * η := by
    have h1 := norm_center_le_of_ball_subset h1Kη_pos.le (by linarith) (hQ_in.trans hQ_sub)
    linarith
  have hQ_out : Q ⊆ Metric.closedBall (centroid Q) (1 + (K + 2) * η) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hz0 : ‖z‖ ≤ 1 + η := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hQ_sub hz
    have htri : ‖z - centroid Q‖ ≤ ‖z‖ + ‖centroid Q‖ := norm_sub_le z (centroid Q)
    linarith
  have hQ_vol_pos : 0 < volume Q := volume_pos_of_closedBall h1Kη_pos hQ_in
  -- Map Q back to region R θ N
  have hSN_eq : region R θ N = affine c₁ r₁ '' Q := by
    rw [← hmLt, region_add R θ (m + L) t]
    change region SmL ψ t = affine c₁ r₁ '' region S₁ ψ t
    rw [hSmL_eq_aff, region_affine_image c₁ hr₁_pos hKS₁ ψ t]
  have hSN_cent : centroid (region R θ N) = c₁ + (r₁ : ℂ) * centroid Q := by
    rw [hSN_eq]
    exact centroid_affine_image c₁ hr₁_pos hKQ hQ_vol_pos
  set r' : ℝ := r₁ * (1 - K * η)
  have hr'_pos : 0 < r' := mul_pos hr₁_pos h1Kη_pos
  have hr'_ge : 1 - (K + 1) * δ ≤ r' := by
    have h1 : (1 - (K + 1) * δ) * (1 + η) ≤ sm * (1 - K * η) := by
      dsimp [sm]
      have hKη_le : (K + 1) * η ≤ δ := by nlinarith
      have hnonneg : 0 ≤ (K ^ 2 + K + 1) * (δ * η) := by positivity
      have hdiff : (1 - K * δ) * (1 - K * η) - (1 - (K + 1) * δ) * (1 + η) =
          (δ - (K + 1) * η) + (K ^ 2 + K + 1) * (δ * η) := by ring
      linarith
    have h2 : sm * (1 - K * η) ≤ r₁ * (1 + η) * (1 - K * η) :=
      mul_le_mul_of_nonneg_right hr₁_lb h1Kη_pos.le
    have h3 : r₁ * (1 + η) * (1 - K * η) = r' * (1 + η) := by dsimp [r']; ring
    rw [h3] at h2
    exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)
  have houter_le : r₁ * (1 + (K + 2) * η) ≤ r' * (1 + δ / 2) := by
    dsimp [r']
    have hfac : 1 + (K + 2) * η ≤ (1 - K * η) * (1 + δ / 2) := by
      have hδ_le1 : δ ≤ 1 := by nlinarith
      have hKδ_le : K * η * δ ≤ K * η := mul_le_of_le_one_right (by positivity) hδ_le1
      have hK2 : (K + 2) * η ≤ 3 * K * η := by nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hfac hr₁_pos.le
    linarith
  refine ⟨r', hr'_ge, isCompact_region hKR θ N, convex_region hCR θ N, hr'_pos, ?_, ?_⟩
  · rw [hSN_cent, hSN_eq, ← image_closedBall_affine c₁ (centroid Q) hr₁_pos]
    exact Set.image_mono hQ_in
  · refine (?_ : region R θ N ⊆ Metric.closedBall (centroid (region R θ N)) (r₁ * (1 + (K + 2) * η))).trans
      (Metric.closedBall_subset_closedBall houter_le)
    rw [hSN_cent, hSN_eq, ← image_closedBall_affine c₁ (centroid Q) hr₁_pos]
    exact Set.image_mono hQ_out

end OMA.R_mo_265431_R1_H4_R1_H3_R1
