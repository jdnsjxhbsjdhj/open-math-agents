import OMAReductions.R_mo_265431_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265431_R1_H3

open OMA.S_mo_265431 MeasureTheory Filter Topology
open scoped ENNReal

private instance : IsProbabilityMeasure angleStream := by
  unfold angleStream
  infer_instance

-- Section 1: Basic rotation, centroid, and region invariants

private lemma rotateAbout_self (c : ℂ) (θ : ℝ) : rotateAbout c θ c = c := by
  simp [rotateAbout]

private lemma rotateAbout_neg_rotateAbout (c : ℂ) (θ : ℝ) (z : ℂ) :
    rotateAbout c (-θ) (rotateAbout c θ z) = z := by
  simp only [rotateAbout, add_sub_cancel_left]
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul, add_sub_cancel]

private lemma rotateAbout_add (c : ℂ) (θ₁ θ₂ : ℝ) (z : ℂ) :
    rotateAbout c θ₁ (rotateAbout c θ₂ z) = rotateAbout c (θ₁ + θ₂) z := by
  simp only [rotateAbout, add_sub_cancel_left]
  rw [← mul_assoc, ← Complex.exp_add]
  have h : ((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I = (θ₁ : ℂ) * Complex.I + (θ₂ : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]

private lemma rotateAbout_isometry (c : ℂ) (θ : ℝ) : Isometry (rotateAbout c θ) := by
  intro x y
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  congr 1
  simp only [rotateAbout]
  have hsub : c + Complex.exp ((θ : ℂ) * Complex.I) * (x - c) -
      (c + Complex.exp ((θ : ℂ) * Complex.I) * (y - c)) =
      Complex.exp ((θ : ℂ) * Complex.I) * (x - y) := by ring
  rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private noncomputable def rotateAboutHomeomorph (c : ℂ) (θ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := rotateAbout c θ
  invFun := rotateAbout c (-θ)
  left_inv z := rotateAbout_neg_rotateAbout c θ z
  right_inv z := by
    have h := rotateAbout_neg_rotateAbout c (-θ) z
    simpa only [neg_neg] using h
  continuous_toFun := by unfold rotateAbout; fun_prop
  continuous_invFun := by unfold rotateAbout; fun_prop

private lemma rotateAbout_convex (c : ℂ) (θ : ℝ) {S : Set ℂ} (hS : Convex ℝ S) :
    Convex ℝ (rotateAbout c θ '' S) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  refine ⟨a • x₀ + b • y₀, hS hx₀ hy₀ ha hb hab, ?_⟩
  simp only [rotateAbout, Complex.real_smul]
  have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  linear_combination (c - Complex.exp ((θ : ℂ) * Complex.I) * c) * h1.symm

private lemma rotateAbout_compact (c : ℂ) (θ : ℝ) {S : Set ℂ} (hS : IsCompact S) :
    IsCompact (rotateAbout c θ '' S) :=
  hS.image (rotateAboutHomeomorph c θ).continuous

private lemma rotateAbout_mem_interior (c : ℂ) (θ : ℝ) {S : Set ℂ} (hc : c ∈ interior S) :
    c ∈ interior (rotateAbout c θ '' S) := by
  have hEq : rotateAbout c θ '' S = (rotateAboutHomeomorph c θ) '' S := rfl
  rw [hEq, ← (rotateAboutHomeomorph c θ).image_interior]
  exact ⟨c, hc, rotateAbout_self c θ⟩

private lemma centroid_eq_average {S : Set ℂ} :
    centroid S = ⨍ z, z ∂(volume.restrict S) := by
  simp only [centroid, MeasureTheory.average, Measure.restrict_apply_univ]
  rw [integral_smul_measure]
  simp only [ENNReal.toReal_inv]

private lemma centroid_mem_interior {S : Set ℂ} (hK : IsCompact S) (hC : Convex ℝ S)
    (hI : (interior S).Nonempty) : centroid S ∈ interior S := by
  obtain ⟨x₀, hx₀⟩ := hI
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hcb_sub_int : Metric.closedBall x₀ (ε / 2) ⊆ interior S :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcb_sub_S : Metric.closedBall x₀ (ε / 2) ⊆ S := hcb_sub_int.trans interior_subset
  let μ : Measure ℂ := volume.restrict S
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top⟩
  have hμt_ne : μ (Metric.closedBall x₀ (ε / 2)) ≠ 0 := by
    have hpos : 0 < volume (Metric.ball x₀ (ε / 2)) :=
      Metric.measure_ball_pos volume x₀ (by linarith)
    have hle : volume (Metric.ball x₀ (ε / 2)) ≤ μ (Metric.closedBall x₀ (ε / 2)) := by
      rw [Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hcb_sub_S]
      exact measure_mono Metric.ball_subset_closedBall
    exact ne_of_gt (lt_of_lt_of_le hpos hle)
  have hfs : ∀ᵐ z ∂μ, z ∈ S := ae_restrict_mem hK.isClosed.measurableSet
  have hfi : Integrable (fun z : ℂ => z) μ :=
    continuous_id.continuousOn.integrableOn_compact hK
  have ht_mem : (⨍ z in Metric.closedBall x₀ (ε / 2), z ∂μ) ∈ interior S := by
    apply hcb_sub_int
    have : NeZero (μ.restrict (Metric.closedBall x₀ (ε / 2))) :=
      ⟨by simpa [Measure.restrict_eq_zero] using hμt_ne⟩
    exact Convex.average_mem (μ := μ.restrict (Metric.closedBall x₀ (ε / 2)))
      (convex_closedBall x₀ (ε / 2)) Metric.isClosed_closedBall
      (ae_restrict_mem measurableSet_closedBall) hfi.restrict
  rw [centroid_eq_average]
  exact Convex.average_mem_interior_of_set hC hμt_ne hfs hfi ht_mem

private lemma region_invariants {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) :
    ∀ n : ℕ, IsCompact (region R θ n) ∧ Convex ℝ (region R θ n) ∧
      (interior (region R θ n)).Nonempty := by
  intro n
  induction n with
  | zero => exact ⟨hK, hC, hI⟩
  | succ n ih =>
    obtain ⟨hKn, hCn, hIn⟩ := ih
    have hvol_pos : 0 < volume (region R θ n) := by
      obtain ⟨x, hx⟩ := hIn
      exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x, hx⟩)
        (measure_mono interior_subset)
    have hvol_lt : volume (region R θ n) < ∞ := hKn.measure_lt_top
    have hstep : region R θ (n + 1) =
        region R θ n ∩ rotateAbout (centroid (region R θ n)) (θ n) '' region R θ n := by
      simp [region, hvol_pos, hvol_lt]
    rw [hstep]
    refine ⟨hKn.inter_right (rotateAbout_compact _ _ hKn).isClosed,
      hCn.inter (rotateAbout_convex _ _ hCn), ?_⟩
    have hc : centroid (region R θ n) ∈ interior (region R θ n) :=
      centroid_mem_interior hKn hCn hIn
    rw [interior_inter]
    exact ⟨centroid (region R θ n), hc, rotateAbout_mem_interior _ _ hc⟩

private lemma region_succ_eq {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) (n : ℕ) :
    region R θ (n + 1) =
      region R θ n ∩ rotateAbout (centroid (region R θ n)) (θ n) '' region R θ n := by
  obtain ⟨hKn, _, hIn⟩ := region_invariants hK hC hI θ n
  have hvol_pos : 0 < volume (region R θ n) := by
    obtain ⟨x, hx⟩ := hIn
    exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x, hx⟩)
      (measure_mono interior_subset)
  have hvol_lt : volume (region R θ n) < ∞ := hKn.measure_lt_top
  simp [region, hvol_pos, hvol_lt]

private lemma region_antitone {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) : Antitone (region R θ) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [region_succ_eq hK hC hI θ n]
  exact Set.inter_subset_left

private lemma region_add (R : Set ℂ) (θ : ℕ → ℝ) (m k : ℕ) :
    region R θ (m + k) = region (region R θ m) (fun j => θ (m + j)) k := by
  induction k with
  | zero => simp [region]
  | succ k ih => rw [← Nat.add_assoc]; simp only [region, ih]

private lemma region_depends_prefix (R : Set ℂ) (θ₁ θ₂ : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, θ₁ i = θ₂ i) : region R θ₁ n = region R θ₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev : region R θ₁ n = region R θ₂ n := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hcur : θ₁ n = θ₂ n := h n (Nat.lt_succ_self n)
    simp only [region, hprev, hcur]

private lemma iInter_region_shift {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) (m : ℕ) :
    (⋂ n : ℕ, region R θ n) = ⋂ k : ℕ, region (region R θ m) (fun j => θ (m + j)) k := by
  apply Set.Subset.antisymm
  · intro z hz
    refine Set.mem_iInter.mpr fun k => ?_
    rw [← region_add]
    exact Set.mem_iInter.mp hz (m + k)
  · intro z hz
    refine Set.mem_iInter.mpr fun n => ?_
    have hmem : z ∈ region R θ (m + n) := by
      rw [region_add]
      exact Set.mem_iInter.mp hz n
    exact region_antitone hK hC hI θ (Nat.le_add_left n m) hmem

-- Section 2: Measurability of posArea and product measure splitting (same as H2)

private lemma region_continuous_props {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (n : ℕ) :
    (∀ θ₀ : ℕ → ℝ, ∀ z ∈ interior (region R θ₀ n),
      ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Metric.ball z δ ⊆ interior (region R θ n)) ∧
    (∀ θ₀ : ℕ → ℝ, ∀ z, z ∉ region R θ₀ n →
      ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Disjoint (Metric.ball z δ) (region R θ n)) ∧
    Continuous (fun θ : ℕ → ℝ => (volume (region R θ n)).toReal) ∧
    Continuous (fun θ : ℕ → ℝ => centroid (region R θ n)) := by
  have hcont_of_stab : ∀ k : ℕ,
      (∀ θ₀ : ℕ → ℝ, ∀ z ∈ interior (region R θ₀ k),
        ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Metric.ball z δ ⊆ interior (region R θ k)) →
      (∀ θ₀ : ℕ → ℝ, ∀ z, z ∉ region R θ₀ k →
        ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Disjoint (Metric.ball z δ) (region R θ k)) →
      Continuous (fun θ : ℕ → ℝ => (volume (region R θ k)).toReal) ∧
      Continuous (fun θ : ℕ → ℝ => centroid (region R θ k)) := by
    intro k hint hext
    have hseq_vol : SeqContinuous (fun θ : ℕ → ℝ => (volume (region R θ k)).toReal) := by
      intro u θ₀ hu
      have hconv_ind : ∀ᵐ z ∂volume,
          Tendsto (fun m => (region R (u m) k).indicator (fun _ : ℂ => (1 : ℝ)) z)
            atTop (𝓝 ((region R θ₀ k).indicator (fun _ : ℂ => (1 : ℝ)) z)) := by
        have hfront : volume (frontier (region R θ₀ k)) = 0 :=
          (region_invariants hK hC hI θ₀ k).2.1.addHaar_frontier (μ := volume)
        have hae : ∀ᵐ z ∂volume, z ∉ frontier (region R θ₀ k) := by rw [ae_iff]; simpa using hfront
        filter_upwards [hae] with z hz
        have hcl : closure (region R θ₀ k) = region R θ₀ k :=
          (region_invariants hK hC hI θ₀ k).1.isClosed.closure_eq
        by_cases hmem : z ∈ region R θ₀ k
        · have hz_int : z ∈ interior (region R θ₀ k) := by
            by_contra hni; exact hz ⟨by rwa [hcl], hni⟩
          obtain ⟨δ, hδpos, hball⟩ := hint θ₀ z hz_int
          have hev : ∀ᶠ m in atTop, z ∈ region R (u m) k := by
            filter_upwards [hu.eventually hball] with m hm
            exact interior_subset (hm (Metric.mem_ball_self hδpos))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with m hm
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hm]
        · obtain ⟨δ, hδpos, hdisj⟩ := hext θ₀ z hmem
          have hev : ∀ᶠ m in atTop, z ∉ region R (u m) k := by
            filter_upwards [hu.eventually hdisj] with m hm
            exact Set.disjoint_left.mp hm (Metric.mem_ball_self hδpos)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with m hm
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hm]
      have hdom := tendsto_integral_of_dominated_convergence
        (bound := R.indicator (fun _ : ℂ => (1 : ℝ)))
        (fun m => (aestronglyMeasurable_const.indicator
          (region_invariants hK hC hI (u m) k).1.isClosed.measurableSet))
        ((integrableOn_const (hs := ne_of_lt hK.measure_lt_top)).integrable_indicator
          hK.isClosed.measurableSet)
        (fun m => Eventually.of_forall fun z => by
          have hsub : region R (u m) k ⊆ R := region_antitone hK hC hI (u m) (Nat.zero_le k)
          by_cases hz : z ∈ region R (u m) k
          · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub hz)]
          · by_cases hzR : z ∈ R <;> simp [Set.indicator_of_notMem hz, hzR])
        hconv_ind
      have heq_vol : ∀ θ : ℕ → ℝ,
          ∫ z, (region R θ k).indicator (fun _ : ℂ => (1 : ℝ)) z ∂volume =
            (volume (region R θ k)).toReal := by
        intro θ
        rw [integral_indicator (region_invariants hK hC hI θ k).1.isClosed.measurableSet,
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      change Tendsto (fun m => (volume (region R (u m) k)).toReal) atTop
        (𝓝 (volume (region R θ₀ k)).toReal)
      simpa only [heq_vol] using hdom
    have hseq_int : SeqContinuous (fun θ : ℕ → ℝ => ∫ z in region R θ k, z ∂volume) := by
      intro u θ₀ hu
      have hconv_ind : ∀ᵐ z ∂volume,
          Tendsto (fun m => (region R (u m) k).indicator id z)
            atTop (𝓝 ((region R θ₀ k).indicator id z)) := by
        have hfront : volume (frontier (region R θ₀ k)) = 0 :=
          (region_invariants hK hC hI θ₀ k).2.1.addHaar_frontier (μ := volume)
        have hae : ∀ᵐ z ∂volume, z ∉ frontier (region R θ₀ k) := by rw [ae_iff]; simpa using hfront
        filter_upwards [hae] with z hz
        have hcl : closure (region R θ₀ k) = region R θ₀ k :=
          (region_invariants hK hC hI θ₀ k).1.isClosed.closure_eq
        by_cases hmem : z ∈ region R θ₀ k
        · have hz_int : z ∈ interior (region R θ₀ k) := by
            by_contra hni; exact hz ⟨by rwa [hcl], hni⟩
          obtain ⟨δ, hδpos, hball⟩ := hint θ₀ z hz_int
          have hev : ∀ᶠ m in atTop, z ∈ region R (u m) k := by
            filter_upwards [hu.eventually hball] with m hm
            exact interior_subset (hm (Metric.mem_ball_self hδpos))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with m hm
          simp [Set.indicator_of_mem hmem, Set.indicator_of_mem hm]
        · obtain ⟨δ, hδpos, hdisj⟩ := hext θ₀ z hmem
          have hev : ∀ᶠ m in atTop, z ∉ region R (u m) k := by
            filter_upwards [hu.eventually hdisj] with m hm
            exact Set.disjoint_left.mp hm (Metric.mem_ball_self hδpos)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hev] with m hm
          simp [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hm]
      have hdom := tendsto_integral_of_dominated_convergence
        (bound := R.indicator (fun z : ℂ => ‖z‖))
        (fun m => (continuous_id.aestronglyMeasurable.indicator
          (region_invariants hK hC hI (u m) k).1.isClosed.measurableSet))
        ((continuous_norm.continuousOn.integrableOn_compact hK).integrable_indicator
          hK.isClosed.measurableSet)
        (fun m => Eventually.of_forall fun z => by
          have hsub : region R (u m) k ⊆ R := region_antitone hK hC hI (u m) (Nat.zero_le k)
          by_cases hz : z ∈ region R (u m) k
          · simp [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub hz)]
          · by_cases hzR : z ∈ R <;> simp [Set.indicator_of_notMem hz, hzR])
        hconv_ind
      have heq_int : ∀ θ : ℕ → ℝ,
          ∫ z, (region R θ k).indicator id z ∂volume = ∫ z in region R θ k, z ∂volume := fun θ =>
        integral_indicator (region_invariants hK hC hI θ k).1.isClosed.measurableSet
      change Tendsto (fun m => ∫ z in region R (u m) k, z ∂volume) atTop
        (𝓝 (∫ z in region R θ₀ k, z ∂volume))
      simpa only [heq_int] using hdom
    have hcv := hseq_vol.continuous
    have hci := hseq_int.continuous
    refine ⟨hcv, ?_⟩
    unfold centroid
    refine (hcv.inv₀ ?_).smul hci
    intro θ
    obtain ⟨hKθ, _, hIθ⟩ := region_invariants hK hC hI θ k
    have hpos : 0 < volume (region R θ k) := by
      obtain ⟨x, hx⟩ := hIθ
      exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x, hx⟩)
        (measure_mono interior_subset)
    exact ne_of_gt (ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hKθ.measure_lt_top))
  induction n with
  | zero =>
    have hint0 : ∀ θ₀ : ℕ → ℝ, ∀ z ∈ interior (region R θ₀ 0),
        ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Metric.ball z δ ⊆ interior (region R θ 0) := by
      intro θ₀ z hz
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
      exact ⟨δ, hδpos, Eventually.of_forall fun _ => hball⟩
    have hext0 : ∀ θ₀ : ℕ → ℝ, ∀ z, z ∉ region R θ₀ 0 →
        ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Disjoint (Metric.ball z δ) (region R θ 0) := by
      intro θ₀ z hz
      obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z hz
      exact ⟨δ, hδpos, Eventually.of_forall fun _ => Set.disjoint_left.mpr fun x hx => hball hx⟩
    exact ⟨hint0, hext0, hcont_of_stab 0 hint0 hext0⟩
  | succ n ih =>
    obtain ⟨hint_n, hext_n, _, hcont_c⟩ := ih
    let g : (ℕ → ℝ) → ℂ → ℂ := fun θ z => rotateAbout (centroid (region R θ n)) (-(θ n)) z
    have hg_cont : ∀ z : ℂ, Continuous (fun θ : ℕ → ℝ => g θ z) := by
      intro z; dsimp [g, rotateAbout]
      have hθn : Continuous (fun θ : ℕ → ℝ => θ n) := continuous_apply n
      fun_prop
    have hg_mem_iff : ∀ θ z, z ∈ region R θ (n + 1) ↔
        z ∈ region R θ n ∧ g θ z ∈ region R θ n := by
      intro θ z; rw [region_succ_eq hK hC hI θ n]
      constructor
      · rintro ⟨hz1, w, hw, rfl⟩
        exact ⟨hz1, by simpa [g, rotateAbout_neg_rotateAbout] using hw⟩
      · rintro ⟨hz1, hz2⟩
        refine ⟨hz1, g θ z, hz2, ?_⟩
        dsimp [g]; have h := rotateAbout_neg_rotateAbout (centroid (region R θ n)) (-(θ n)) z
        simpa only [neg_neg] using h
    have hg_int_iff : ∀ θ z, z ∈ interior (region R θ (n + 1)) ↔
        z ∈ interior (region R θ n) ∧ g θ z ∈ interior (region R θ n) := by
      intro θ z; rw [region_succ_eq hK hC hI θ n, interior_inter]
      have hEq : rotateAbout (centroid (region R θ n)) (θ n) '' region R θ n =
          (rotateAboutHomeomorph (centroid (region R θ n)) (θ n)) '' region R θ n := rfl
      rw [hEq, ← (rotateAboutHomeomorph (centroid (region R θ n)) (θ n)).image_interior]
      constructor
      · rintro ⟨hz1, w, hw, rfl⟩
        exact ⟨hz1, by simpa [g, rotateAboutHomeomorph, rotateAbout_neg_rotateAbout] using hw⟩
      · rintro ⟨hz1, hz2⟩
        refine ⟨hz1, g θ z, hz2, ?_⟩
        dsimp [g, rotateAboutHomeomorph]
        have h := rotateAbout_neg_rotateAbout (centroid (region R θ n)) (-(θ n)) z
        simpa only [neg_neg] using h
    have hint_succ : ∀ θ₀ : ℕ → ℝ, ∀ z ∈ interior (region R θ₀ (n + 1)),
        ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Metric.ball z δ ⊆ interior (region R θ (n + 1)) := by
      intro θ₀ z hz; rw [hg_int_iff] at hz
      obtain ⟨δ₁, hδ₁, hb₁⟩ := hint_n θ₀ z hz.1
      obtain ⟨δ₂, hδ₂, hb₂⟩ := hint_n θ₀ (g θ₀ z) hz.2
      have hnear : ∀ᶠ θ in 𝓝 θ₀, dist (g θ z) (g θ₀ z) < δ₂ / 2 :=
        ((hg_cont z).tendsto θ₀).eventually (Metric.ball_mem_nhds (g θ₀ z) (by linarith))
      refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (by linarith), ?_⟩
      filter_upwards [hb₁, hb₂, hnear] with θ h1 h2 h3 x hx
      rw [hg_int_iff]
      have hx1 : x ∈ Metric.ball z δ₁ :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
      have hx2 : dist x z < δ₂ / 2 :=
        lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
      have hgx : g θ x ∈ Metric.ball (g θ₀ z) δ₂ := by
        rw [Metric.mem_ball]
        calc dist (g θ x) (g θ₀ z) ≤ dist (g θ x) (g θ z) + dist (g θ z) (g θ₀ z) :=
              dist_triangle _ _ _
          _ = dist x z + dist (g θ z) (g θ₀ z) := by rw [(rotateAbout_isometry _ _).dist_eq]
          _ < δ₂ / 2 + δ₂ / 2 := add_lt_add hx2 h3
          _ = δ₂ := add_halves δ₂
      exact ⟨h1 hx1, h2 hgx⟩
    have hext_succ : ∀ θ₀ : ℕ → ℝ, ∀ z, z ∉ region R θ₀ (n + 1) →
        ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Disjoint (Metric.ball z δ) (region R θ (n + 1)) := by
      intro θ₀ z hz; rw [hg_mem_iff, not_and_or] at hz
      rcases hz with hz1 | hz2
      · obtain ⟨δ, hδ, hd⟩ := hext_n θ₀ z hz1
        refine ⟨δ, hδ, ?_⟩
        filter_upwards [hd] with θ hθ
        exact hθ.mono_right (region_antitone hK hC hI θ (Nat.le_succ n))
      · obtain ⟨δ, hδ, hd⟩ := hext_n θ₀ (g θ₀ z) hz2
        have hnear : ∀ᶠ θ in 𝓝 θ₀, dist (g θ z) (g θ₀ z) < δ / 2 :=
          ((hg_cont z).tendsto θ₀).eventually (Metric.ball_mem_nhds (g θ₀ z) (by linarith))
        refine ⟨δ / 2, by linarith, ?_⟩
        filter_upwards [hd, hnear] with θ h1 h2
        refine Set.disjoint_left.mpr fun x hx hxmem => ?_
        have hgx_mem : g θ x ∈ region R θ n := (hg_mem_iff θ x).mp hxmem |>.2
        have hgx_ball : g θ x ∈ Metric.ball (g θ₀ z) δ := by
          rw [Metric.mem_ball]
          calc dist (g θ x) (g θ₀ z) ≤ dist (g θ x) (g θ z) + dist (g θ z) (g θ₀ z) :=
                dist_triangle _ _ _
            _ = dist x z + dist (g θ z) (g θ₀ z) := by rw [(rotateAbout_isometry _ _).dist_eq]
            _ < δ / 2 + δ / 2 := add_lt_add hx h2
            _ = δ := add_halves δ
        exact Set.disjoint_left.mp h1 hgx_ball hgx_mem
    exact ⟨hint_succ, hext_succ, hcont_of_stab (n + 1) hint_succ hext_succ⟩

private lemma measurableSet_pos_vol {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) :
    MeasurableSet {θ : ℕ → ℝ | 0 < volume (⋂ n : ℕ, region R θ n)} := by
  have hmeas_n : ∀ n : ℕ, Measurable (fun θ : ℕ → ℝ => (volume (region R θ n)).toReal) :=
    fun n => (region_continuous_props hK hC hI n).2.2.1.measurable
  have hvol_eq : ∀ θ : ℕ → ℝ,
      (0 < volume (⋂ n : ℕ, region R θ n)) ↔
        ∃ k : ℕ, ∀ n : ℕ, (1 / ((k : ℝ) + 1)) ≤ (volume (region R θ n)).toReal := by
    intro θ
    have hKall := fun n => (region_invariants hK hC hI θ n).1
    have hanti := region_antitone hK hC hI θ
    have hL_lt : volume (⋂ n : ℕ, region R θ n) < ∞ :=
      lt_of_le_of_lt (measure_mono (Set.iInter_subset _ 0)) hK.measure_lt_top
    have htend : Tendsto (fun n => (volume (region R θ n)).toReal) atTop
        (𝓝 (volume (⋂ n : ℕ, region R θ n)).toReal) :=
      (ENNReal.tendsto_toReal (ne_of_lt hL_lt)).comp <|
        tendsto_measure_iInter_atTop
          (fun n => (hKall n).isClosed.measurableSet.nullMeasurableSet)
          hanti ⟨0, ne_of_lt hK.measure_lt_top⟩
    constructor
    · intro hpos
      have htr : 0 < (volume (⋂ n : ℕ, region R θ n)).toReal :=
        ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hL_lt)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt htr
      refine ⟨k, fun n => le_trans (le_of_lt hk) ?_⟩
      exact ENNReal.toReal_mono (ne_of_lt (hKall n).measure_lt_top)
        (measure_mono (Set.iInter_subset _ n))
    · rintro ⟨k, hk⟩
      have hge := ge_of_tendsto htend (Eventually.of_forall hk)
      have htr_pos : 0 < (volume (⋂ n : ℕ, region R θ n)).toReal :=
        lt_of_lt_of_le (by positivity) hge
      by_contra h0
      have heq0 : volume (⋂ n : ℕ, region R θ n) = 0 := le_antisymm (not_lt.mp h0) bot_le
      rw [heq0, ENNReal.toReal_zero] at htr_pos
      exact lt_irrefl 0 htr_pos
  have hset : {θ : ℕ → ℝ | 0 < volume (⋂ n : ℕ, region R θ n)} =
      ⋃ k : ℕ, ⋂ n : ℕ, {θ : ℕ → ℝ | 1 / ((k : ℝ) + 1) ≤ (volume (region R θ n)).toReal} := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, hvol_eq]
  rw [hset]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    measurableSet_le measurable_const (hmeas_n n)

private def splitEquiv (m : ℕ) : (ℕ → ℝ) ≃ᵐ (Fin m → ℝ) × (ℕ → ℝ) where
  toFun θ := (fun i : Fin m => θ i.1, fun j : ℕ => θ (m + j))
  invFun p n := if h : n < m then p.1 ⟨n, h⟩ else p.2 (n - m)
  left_inv θ := by
    ext n; by_cases h : n < m
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; omega
  right_inv p := by
    ext i
    · simp [i.isLt]
    · simp [show ¬(m + i < m) by omega]
  measurable_toFun := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_lambda _ fun i => measurable_pi_apply i.1
    · exact measurable_pi_lambda _ fun j => measurable_pi_apply (m + j)
  measurable_invFun := by
    refine measurable_pi_lambda _ fun n => ?_
    dsimp only [Equiv.coe_fn_symm_mk]
    by_cases h : n < m
    · have heq : (fun p : (Fin m → ℝ) × (ℕ → ℝ) => if h' : n < m then p.1 ⟨n, h'⟩ else p.2 (n - m)) =
          fun p => p.1 ⟨n, h⟩ := by ext p; simp [h]
      rw [heq]; exact (measurable_pi_apply (⟨n, h⟩ : Fin m)).comp measurable_fst
    · have heq : (fun p : (Fin m → ℝ) × (ℕ → ℝ) => if h' : n < m then p.1 ⟨n, h'⟩ else p.2 (n - m)) =
          fun p => p.2 (n - m) := by ext p; simp [h]
      rw [heq]; exact (measurable_pi_apply (n - m)).comp measurable_snd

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

-- Section 3: Similarity equivariance (translation, positive scaling, unit rotation)

private noncomputable def mulUnitEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := star u * z
  map_add' x y := mul_add u x y
  map_smul' r x := by simp [Complex.real_smul]; ring
  left_inv z := by
    change star u * (u * z) = z
    have h : star u * u = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    rw [← mul_assoc, h, one_mul]
  right_inv z := by
    change u * (star u * z) = z
    have h : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    rw [← mul_assoc, h, one_mul]
  norm_map' z := by simp [hu]

private lemma volume_mul_unit (u : ℂ) (hu : ‖u‖ = 1) (S : Set ℂ) :
    volume ((fun z => u * z) '' S) = volume S := by
  have hEq : (fun z => u * z) '' S = (mulUnitEquiv u hu).symm ⁻¹' S := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      show (mulUnitEquiv u hu).symm (mulUnitEquiv u hu w) ∈ S
      rwa [(mulUnitEquiv u hu).symm_apply_apply]
    · intro hz; exact ⟨(mulUnitEquiv u hu).symm z, hz, (mulUnitEquiv u hu).apply_symm_apply z⟩
  rw [hEq, (mulUnitEquiv u hu).symm.measurePreserving.measure_preimage_emb
    (mulUnitEquiv u hu).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding]

private lemma integral_mul_unit (u : ℂ) (hu : ‖u‖ = 1) {S : Set ℂ} (_hS : MeasurableSet S) :
    ∫ z in (fun z => u * z) '' S, z ∂volume = u * ∫ z in S, z ∂volume := by
  have hmp := (mulUnitEquiv u hu).measurePreserving
  have hemb := (mulUnitEquiv u hu).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  change ∫ z in (mulUnitEquiv u hu) '' S, z ∂volume = u * ∫ z in S, z ∂volume
  rw [hmp.setIntegral_image_emb hemb (fun z : ℂ => z) S]
  simpa [mulUnitEquiv] using integral_const_mul u (fun z : ℂ => z) (μ := volume.restrict S)

private lemma centroid_mul_unit (u : ℂ) (hu : ‖u‖ = 1) {S : Set ℂ} (hS : MeasurableSet S) :
    centroid ((fun z => u * z) '' S) = u * centroid S := by
  simp only [centroid, volume_mul_unit u hu S, integral_mul_unit u hu hS, Complex.real_smul]
  ring

private lemma volume_add_right (b : ℂ) (S : Set ℂ) :
    volume ((fun z => z + b) '' S) = volume S := by
  have hEq : (fun z => z + b) '' S = (fun z => z + (-b)) ⁻¹' S := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; simpa using hw
    · intro hz; exact ⟨z + (-b), hz, by ring⟩
  rw [hEq, measure_preimage_add_right]

private lemma integral_add_right (b : ℂ) {S : Set ℂ} (hS : MeasurableSet S)
    (hfin : volume S < ∞) (hint : IntegrableOn (fun z : ℂ => z) S volume) :
    ∫ z in (fun z => z + b) '' S, z ∂volume =
      (∫ z in S, z ∂volume) + (volume S).toReal • b := by
  have hmp := measurePreserving_add_right (volume : Measure ℂ) b
  have hemb := (MeasurableEquiv.addRight b).measurableEmbedding
  rw [hmp.setIntegral_image_emb hemb (fun z : ℂ => z) S]
  rw [integral_add hint (integrableOn_const (hs := ne_of_lt hfin))]
  rw [setIntegral_const, Measure.real]

private lemma centroid_add_right (b : ℂ) {S : Set ℂ} (hS : MeasurableSet S)
    (hpos : 0 < volume S) (hfin : volume S < ∞) (hint : IntegrableOn (fun z : ℂ => z) S volume) :
    centroid ((fun z => z + b) '' S) = centroid S + b := by
  simp only [centroid, volume_add_right b S, integral_add_right b hS hfin hint, smul_add]
  have hv : (volume S).toReal ≠ 0 := ne_of_gt (ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hfin))
  rw [smul_smul, inv_mul_cancel₀ hv, one_smul]

open scoped Pointwise in
private lemma volume_smul_pos {r : ℝ} (hr : 0 < r) (S : Set ℂ) :
    volume ((fun z : ℂ => r • z) '' S) = ENNReal.ofReal (r ^ 2) * volume S := by
  have hEq : (fun z : ℂ => r • z) '' S = r • S := rfl
  rw [hEq, Measure.addHaar_smul_of_nonneg volume (le_of_lt hr) S, Complex.finrank_real_complex]

private lemma integral_smul_pos {r : ℝ} (hr : 0 < r) {S : Set ℂ} (hS : MeasurableSet S) :
    ∫ z in (fun z : ℂ => r • z) '' S, z ∂volume = (r ^ 3 : ℝ) • ∫ z in S, z ∂volume := by
  have hsmul_img : (fun z : ℂ => r • z) '' S = (fun z : ℂ => r⁻¹ • z) ⁻¹' S := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; show r⁻¹ • (r • w) ∈ S; rwa [inv_smul_smul₀ (ne_of_gt hr)]
    · intro hz; exact ⟨r⁻¹ • z, hz, smul_inv_smul₀ (ne_of_gt hr) z⟩
  have hS' : MeasurableSet ((fun z : ℂ => r • z) '' S) := by
    rw [hsmul_img]; exact (measurable_const_smul r⁻¹) hS
  have hlhs : ∫ z in (fun z : ℂ => r • z) '' S, z ∂volume =
      ∫ z, ((fun z : ℂ => r • z) '' S).indicator id z ∂volume := (integral_indicator hS').symm
  have hrhs : ∫ z in S, z ∂volume = ∫ z, S.indicator id z ∂volume := (integral_indicator hS).symm
  rw [hlhs, hrhs]
  have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun z : ℂ => ((fun z : ℂ => r • z) '' S).indicator id z) r (hR := le_of_lt hr)
  rw [Complex.finrank_real_complex] at hcomp
  have hind : (fun z : ℂ => ((fun z : ℂ => r • z) '' S).indicator id (r • z)) =
      fun z : ℂ => r • S.indicator id z := by
    ext z
    by_cases hz : z ∈ S
    · have hz' : r • z ∈ (fun z : ℂ => r • z) '' S := ⟨z, hz, rfl⟩
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]; rfl
    · have hz' : r • z ∉ (fun z : ℂ => r • z) '' S := by
        rintro ⟨w, hw, heq⟩
        have : w = z := smul_right_injective ℂ (ne_of_gt hr) heq
        exact hz (this ▸ hw)
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz, smul_zero]
  rw [hind, integral_smul] at hcomp
  have hsol : ∫ z, ((fun z : ℂ => r • z) '' S).indicator id z ∂volume =
      (r ^ 2 * r) • ∫ z, S.indicator id z ∂volume := by
    have := congr_arg (fun v : ℂ => (r ^ 2 : ℝ) • v) hcomp
    simp only [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (ne_of_gt hr)), one_smul] at this
    exact this.symm
  exact hsol

private lemma centroid_smul_pos {r : ℝ} (hr : 0 < r) {S : Set ℂ} (hS : MeasurableSet S) :
    centroid ((fun z : ℂ => r • z) '' S) = r • centroid S := by
  simp only [centroid, volume_smul_pos hr S, integral_smul_pos hr hS,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r), mul_inv_rev, smul_smul]
  congr 1
  have hr_ne : r ≠ 0 := ne_of_gt hr
  field_simp [hr_ne]

private noncomputable def simMap (r : ℝ) (b : ℂ) (z : ℂ) : ℂ := r • (z + b)

private lemma simMap_eq_comp (r : ℝ) (b : ℂ) (S : Set ℂ) :
    simMap r b '' S = (fun z : ℂ => r • z) '' ((fun z => z + b) '' S) := by
  ext z; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x + b, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩

private lemma simMap_volume {r : ℝ} (hr : 0 < r) (b : ℂ) (S : Set ℂ) :
    volume (simMap r b '' S) = ENNReal.ofReal (r ^ 2) * volume S := by
  rw [simMap_eq_comp, volume_smul_pos hr, volume_add_right]

private lemma simMap_rotateAbout (r : ℝ) (b c : ℂ) (θ : ℝ) (z : ℂ) :
    rotateAbout (simMap r b c) θ (simMap r b z) = simMap r b (rotateAbout c θ z) := by
  simp only [simMap, rotateAbout, Complex.real_smul]; ring

private lemma simMap_region {r : ℝ} (hr : 0 < r) (b : ℂ) {R : Set ℂ} (hK : IsCompact R)
    (hC : Convex ℝ R) (hI : (interior R).Nonempty) (θ : ℕ → ℝ) (n : ℕ) :
    region (simMap r b '' R) θ n = simMap r b '' (region R θ n) := by
  have hsim_K : ∀ {S : Set ℂ}, IsCompact S → IsCompact (simMap r b '' S) := fun hS =>
    hS.image (by unfold simMap; fun_prop)
  have hsim_C : ∀ {S : Set ℂ}, Convex ℝ S → Convex ℝ (simMap r b '' S) := by
    intro S hS x hx y hy a s ha hs has
    obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨a • x₀ + s • y₀, hS hx₀ hy₀ ha hs has, ?_⟩
    simp only [simMap, Complex.real_smul]
    have h1 : (a : ℂ) + (s : ℂ) = 1 := by exact_mod_cast has
    linear_combination (r : ℂ) * b * h1.symm
  let hsim_homeo : ℂ ≃ₜ ℂ :=
    { toFun := simMap r b
      invFun := fun z => r⁻¹ • z - b
      left_inv := fun z => by
        change r⁻¹ • (r • (z + b)) - b = z
        rw [inv_smul_smul₀ (ne_of_gt hr), add_sub_cancel_right]
      right_inv := fun z => by
        change r • (r⁻¹ • z - b + b) = z
        rw [sub_add_cancel, smul_inv_smul₀ (ne_of_gt hr)]
      continuous_toFun := by unfold simMap; fun_prop
      continuous_invFun := by fun_prop }
  have hsim_I : ∀ {S : Set ℂ}, (interior S).Nonempty → (interior (simMap r b '' S)).Nonempty := by
    rintro S ⟨x, hx⟩
    have hEq : simMap r b '' S = hsim_homeo '' S := by rfl
    rw [hEq, ← hsim_homeo.image_interior]
    exact ⟨hsim_homeo x, x, hx, rfl⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hKn, hCn, hIn⟩ := region_invariants hK hC hI θ n
    rw [region_succ_eq (hsim_K hK) (hsim_C hC) (hsim_I hI) θ n,
      region_succ_eq hK hC hI θ n, ih]
    have hvol_pos : 0 < volume (region R θ n) := by
      obtain ⟨x, hx⟩ := hIn
      exact lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨x, hx⟩)
        (measure_mono interior_subset)
    have hcent : centroid (simMap r b '' region R θ n) = simMap r b (centroid (region R θ n)) := by
      rw [simMap_eq_comp, centroid_smul_pos hr ((hKn.image (continuous_add_right b)).isClosed.measurableSet),
        centroid_add_right b hKn.isClosed.measurableSet hvol_pos hKn.measure_lt_top
          (continuous_id.continuousOn.integrableOn_compact hKn)]
      rfl
    rw [hcent]
    ext z; constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, ⟨w, hw, rfl⟩, hyz⟩⟩
      refine ⟨x, ⟨hx, w, hw, ?_⟩, rfl⟩
      rw [simMap_rotateAbout] at hyz
      exact hsim_homeo.injective (by exact hyz)
    · rintro ⟨x, ⟨hx, w, hw, hwx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, simMap r b w, ⟨w, hw, rfl⟩, by rw [simMap_rotateAbout, hwx]⟩

private lemma posArea_simMap {r : ℝ} (hr : 0 < r) (b : ℂ) {R : Set ℂ} (hK : IsCompact R)
    (hC : Convex ℝ R) (hI : (interior R).Nonempty) :
    {θ : ℕ → ℝ | 0 < volume (⋂ n : ℕ, region (simMap r b '' R) θ n)} =
      {θ : ℕ → ℝ | 0 < volume (⋂ n : ℕ, region R θ n)} := by
  ext θ
  simp only [Set.mem_ofPred_eq]
  have hsim_bij : Function.Bijective (simMap r b) := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨r⁻¹ • y - b, ?_⟩⟩
    · simp only [simMap] at hxy
      exact add_right_cancel (smul_right_injective ℂ (ne_of_gt hr) hxy)
    · change r • (r⁻¹ • y - b + b) = y
      rw [sub_add_cancel, smul_inv_smul₀ (ne_of_gt hr)]
  have hinter : (⋂ n : ℕ, region (simMap r b '' R) θ n) =
      simMap r b '' (⋂ n : ℕ, region R θ n) := by
    simp_rw [simMap_region hr b hK hC hI θ]
    exact (Set.image_iInter hsim_bij (region R θ)).symm
  rw [hinter, simMap_volume hr b]
  have hr2 : 0 < ENNReal.ofReal (r ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)
  constructor
  · intro hpos
    by_contra h0
    have heq : volume (⋂ n : ℕ, region R θ n) = 0 := le_antisymm (not_lt.mp h0) bot_le
    rw [heq, mul_zero] at hpos; exact lt_irrefl 0 hpos
  · intro hpos
    exact ENNReal.mul_pos (ne_of_gt hr2) (ne_of_gt hpos)

-- Section 4: Winternitz 2D centroid width bound

private lemma winternitz_re {K : Set ℂ} (hK : IsCompact K) (hC : Convex ℝ K)
    (hI : (interior K).Nonempty) (hcent : centroid K = 0) :
    let a := sInf (Complex.re '' K)
    let b := sSup (Complex.re '' K)
    a < 0 ∧ 0 < b ∧ -a ≤ 2 * b := by
  intro a b
  have h0_int : (0 : ℂ) ∈ interior K := hcent ▸ centroid_mem_interior hK hC hI
  obtain ⟨ρ, hρpos, hball0⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : ℂ) h0_int
  have hK_ne : K.Nonempty := ⟨0, interior_subset h0_int⟩
  have hreK_cpt : IsCompact (Complex.re '' K) := hK.image Complex.continuous_re
  have hreK_ne : (Complex.re '' K).Nonempty := hK_ne.image _
  have ha_mem : a ∈ Complex.re '' K := hreK_cpt.sInf_mem hreK_ne
  have hb_mem : b ∈ Complex.re '' K := hreK_cpt.sSup_mem hreK_ne
  have ha_le : ∀ z ∈ K, a ≤ z.re := fun z hz => csInf_le hreK_cpt.bddBelow ⟨z, hz, rfl⟩
  have hle_b : ∀ z ∈ K, z.re ≤ b := fun z hz => le_csSup hreK_cpt.bddAbove ⟨z, hz, rfl⟩
  have ha_lt0 : a < 0 := by
    have hmem : (⟨-(ρ / 2), 0⟩ : ℂ) ∈ K := interior_subset <| hball0 <| by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
      have hsq : -(ρ / 2) * -(ρ / 2) + 0 * 0 = (ρ / 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (le_of_lt (half_pos hρpos))]
      linarith
    exact lt_of_le_of_lt (ha_le _ hmem) (by linarith)
  have hb_pos : 0 < b := by
    have hmem : (⟨ρ / 2, 0⟩ : ℂ) ∈ K := interior_subset <| hball0 <| by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
      have hsq : ρ / 2 * (ρ / 2) + 0 * 0 = (ρ / 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (le_of_lt (half_pos hρpos))]
      linarith
    exact lt_of_lt_of_le (by linarith) (hle_b _ hmem)
  refine ⟨ha_lt0, hb_pos, ?_⟩
  -- Define slice length L(x) = (volume {y : ℝ | ⟨x, y⟩ ∈ K}).toReal
  let slice : ℝ → Set ℝ := fun x => {y : ℝ | (⟨x, y⟩ : ℂ) ∈ K}
  let L : ℝ → ℝ := fun x => (volume (slice x)).toReal
  have hslice_cpt : ∀ x, IsCompact (slice x) := by
    intro x
    have hclosed : IsClosed (slice x) :=
      hK.isClosed.preimage (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id))
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    refine IsCompact.of_isClosed_subset (isCompact_Icc (a := -M) (b := M)) hclosed fun y hy => ?_
    have hnorm : ‖(⟨x, y⟩ : ℂ)‖ ≤ M := by
      have := hM hy; simpa [Metric.mem_closedBall, dist_zero_right] using this
    have habs : |y| ≤ M := le_trans (Complex.abs_im_le_norm (⟨x, y⟩ : ℂ)) hnorm
    exact abs_le.mp habs
  have hslice_conv : ∀ x, Convex ℝ (slice x) := by
    intro x y₁ hy₁ y₂ hy₂ t₁ t₂ ht₁ ht₂ ht12
    have hmem := hC hy₁ hy₂ ht₁ ht₂ ht12
    have heq : t₁ • (⟨x, y₁⟩ : ℂ) + t₂ • (⟨x, y₂⟩ : ℂ) = ⟨x, t₁ * y₁ + t₂ * y₂⟩ := by
      apply Complex.ext
      · simp [Complex.real_smul]; linear_combination x * ht12
      · simp [Complex.real_smul]
    rwa [heq] at hmem
  have hslice_ne : ∀ x ∈ Set.Icc a b, (slice x).Nonempty := by
    intro x hx
    obtain ⟨za, hza, hza_re⟩ := ha_mem
    obtain ⟨zb, hzb, hzb_re⟩ := hb_mem
    have hba : 0 < b - a := by linarith
    let t : ℝ := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) (le_of_lt hba)
    have ht1 : t ≤ 1 := (div_le_one hba).mpr (by linarith [hx.2])
    have hmem := hC hza hzb (a := 1 - t) (b := t) (sub_nonneg.mpr ht1) ht0 (by ring)
    refine ⟨(1 - t) * za.im + t * zb.im, ?_⟩
    have heq : (1 - t) • za + t • zb = ⟨x, (1 - t) * za.im + t * zb.im⟩ := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hza_re, hzb_re]
        dsimp [t]; field_simp [ne_of_gt hba]; ring
      · simp [Complex.real_smul]
    rwa [heq] at hmem
  have hL_eq_sub : ∀ x ∈ Set.Icc a b, L x = sSup (slice x) - sInf (slice x) := by
    intro x hx
    have hne := hslice_ne x hx
    have hcpt := hslice_cpt x
    have hconv := hslice_conv x
    have heq_Icc : slice x = Set.Icc (sInf (slice x)) (sSup (slice x)) := by
      apply Set.Subset.antisymm
      · intro y hy; exact ⟨csInf_le hcpt.bddBelow hy, le_csSup hcpt.bddAbove hy⟩
      · intro y hy
        exact hconv.ordConnected.out (hcpt.sInf_mem hne) (hcpt.sSup_mem hne) hy
    dsimp [L]
    conv_lhs => rw [heq_Icc]
    rw [Real.volume_Icc, ENNReal.toReal_ofReal]
    obtain ⟨y, hy⟩ := hne
    exact sub_nonneg.mpr (le_trans (csInf_le hcpt.bddBelow hy) (le_csSup hcpt.bddAbove hy))
  have hL_concave : ∀ x₁ ∈ Set.Icc a b, ∀ x₂ ∈ Set.Icc a b, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * L x₁ + t * L x₂ ≤ L ((1 - t) * x₁ + t * x₂) := by
    intro x₁ hx₁ x₂ hx₂ t ht0 ht1
    have hx_mem : (1 - t) * x₁ + t * x₂ ∈ Set.Icc a b :=
      (convex_Icc a b) hx₁ hx₂ (sub_nonneg.mpr ht1) ht0 (by ring)
    rw [hL_eq_sub x₁ hx₁, hL_eq_sub x₂ hx₂, hL_eq_sub _ hx_mem]
    have hcomb : ∀ y₁ ∈ slice x₁, ∀ y₂ ∈ slice x₂,
        (1 - t) * y₁ + t * y₂ ∈ slice ((1 - t) * x₁ + t * x₂) := by
      intro y₁ hy₁ y₂ hy₂
      have hmem := hC hy₁ hy₂ (sub_nonneg.mpr ht1) ht0 (by ring)
      have heq : (1 - t) • (⟨x₁, y₁⟩ : ℂ) + t • (⟨x₂, y₂⟩ : ℂ) =
          ⟨(1 - t) * x₁ + t * x₂, (1 - t) * y₁ + t * y₂⟩ := by
        apply Complex.ext <;> simp [Complex.real_smul]
      rwa [heq] at hmem
    have hsup : (1 - t) * sSup (slice x₁) + t * sSup (slice x₂) ≤
        sSup (slice ((1 - t) * x₁ + t * x₂)) :=
      le_csSup (hslice_cpt _).bddAbove
        (hcomb _ ((hslice_cpt x₁).sSup_mem (hslice_ne x₁ hx₁)) _
          ((hslice_cpt x₂).sSup_mem (hslice_ne x₂ hx₂)))
    have hinf : sInf (slice ((1 - t) * x₁ + t * x₂)) ≤
        (1 - t) * sInf (slice x₁) + t * sInf (slice x₂) :=
      csInf_le (hslice_cpt _).bddBelow
        (hcomb _ ((hslice_cpt x₁).sInf_mem (hslice_ne x₁ hx₁)) _
          ((hslice_cpt x₂).sInf_mem (hslice_ne x₂ hx₂)))
    linarith
  have hL0_pos : 0 < L 0 := by
    have hsub : Set.Icc (-(ρ / 2)) (ρ / 2) ⊆ slice 0 := by
      intro y hy
      show (⟨0, y⟩ : ℂ) ∈ K
      apply interior_subset; apply hball0
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
      have hsq : 0 * 0 + y * y = y ^ 2 := by ring
      rw [hsq, Real.sqrt_sq_eq_abs]
      have : |y| ≤ ρ / 2 := abs_le.mpr hy
      linarith
    have hvol : ENNReal.ofReal ρ ≤ volume (slice 0) := by
      calc ENNReal.ofReal ρ = volume (Set.Icc (-(ρ / 2)) (ρ / 2)) := by
            rw [Real.volume_Icc]; congr 1; ring
        _ ≤ volume (slice 0) := measure_mono hsub
    have htr := ENNReal.toReal_mono (ne_of_lt (hslice_cpt 0).measure_lt_top) hvol
    rw [ENNReal.toReal_ofReal (le_of_lt hρpos)] at htr
    exact lt_of_lt_of_le hρpos htr
  have hL_nonneg : ∀ x, 0 ≤ L x := fun _ => ENNReal.toReal_nonneg
  -- Step: ∫ x in Icc a b, x * L x = 0 by Fubini
  have hint_zero : ∫ x in Set.Icc a b, x * L x ∂volume = 0 := by
    have hvol_pos : 0 < volume K :=
      lt_of_lt_of_le (isOpen_interior.measure_pos volume hI) (measure_mono interior_subset)
    have hK_int_zero : ∫ z in K, z ∂volume = 0 := by
      have hv : (volume K).toReal ≠ 0 :=
        ne_of_gt (ENNReal.toReal_pos (ne_of_gt hvol_pos) (ne_of_lt hK.measure_lt_top))
      have := hcent
      unfold centroid at this
      exact (smul_eq_zero.mp this).resolve_left (inv_ne_zero hv)
    have hre_zero : ∫ z in K, z.re ∂volume = 0 := by
      have hcomm := Complex.reCLM.integral_comp_comm
        (continuous_id.continuousOn.integrableOn_compact (μ := volume) hK)
      simpa [hK_int_zero] using hcomm
    let f : ℝ × ℝ → ℝ := (Complex.measurableEquivRealProd '' K).indicator (fun p => p.1)
    have hf_int : Integrable f volume := by
      have hK_img_cpt : IsCompact (Complex.measurableEquivRealProd '' K) :=
        hK.image Complex.equivRealProdCLM.continuous
      exact (continuous_fst.continuousOn.integrableOn_compact hK_img_cpt).integrable_indicator
        hK_img_cpt.isClosed.measurableSet
    have hprod_eq : ∫ p : ℝ × ℝ, f p ∂volume = 0 := by
      have hK_img_meas : MeasurableSet (Complex.measurableEquivRealProd '' K) :=
        (hK.image Complex.equivRealProdCLM.continuous).isClosed.measurableSet
      rw [integral_indicator hK_img_meas,
        Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
          Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => p.1) K]
      exact hre_zero
    have hfub : ∫ x : ℝ, ∫ y : ℝ, f (x, y) ∂volume ∂volume = 0 := by
      rw [← integral_prod f hf_int]; exact hprod_eq
    have hinner : ∀ x : ℝ, ∫ y : ℝ, f (x, y) ∂volume = x * L x := by
      intro x
      have heq : (fun y : ℝ => f (x, y)) = (slice x).indicator (fun _ => x) := by
        ext y
        have hmem_iff : (x, y) ∈ Complex.measurableEquivRealProd '' K ↔ y ∈ slice x := by
          constructor
          · rintro ⟨z, hz, hzeq⟩
            have hz' : z = ⟨x, y⟩ := by
              apply Complex.ext
              · exact congr_arg Prod.fst hzeq
              · exact congr_arg Prod.snd hzeq
            show (⟨x, y⟩ : ℂ) ∈ K
            rwa [← hz']
          · intro hy; exact ⟨⟨x, y⟩, hy, rfl⟩
        by_cases hy : y ∈ slice x
        · simp [f, Set.indicator_of_mem (hmem_iff.mpr hy), Set.indicator_of_mem hy]
        · simp [f, Set.indicator_of_notMem (mt hmem_iff.mp hy), Set.indicator_of_notMem hy]
      rw [heq, integral_indicator (hslice_cpt x).isClosed.measurableSet,
        setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    simp_rw [hinner] at hfub
    have hsupp : ∀ x, x ∉ Set.Icc a b → x * L x = 0 := by
      intro x hx
      have hemp : slice x = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro y hy
        exact hx ⟨ha_le _ hy, hle_b _ hy⟩
      simp [L, hemp]
    rw [← integral_indicator measurableSet_Icc]
    have heq_ind : (Set.Icc a b).indicator (fun x => x * L x) = fun x => x * L x := by
      ext x; by_cases hx : x ∈ Set.Icc a b
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hsupp x hx]
    rw [heq_ind, hfub]
  -- Pointwise upper bound on [a, b]: x * L x ≤ x * ((L 0 / (-a)) * (x - a))
  have hpt : ∀ x ∈ Set.Icc a b, x * L x ≤ (L 0 / (-a)) * (x * (x - a)) := by
    intro x hx
    have hma_pos : 0 < -a := by linarith
    have ha_in : a ∈ Set.Icc a b := ⟨le_refl a, by linarith⟩
    have h0_in : (0 : ℝ) ∈ Set.Icc a b := ⟨le_of_lt ha_lt0, le_of_lt hb_pos⟩
    by_cases hx0 : x ≤ 0
    · let t : ℝ := (x - a) / (-a)
      have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) (le_of_lt hma_pos)
      have ht1 : t ≤ 1 := (div_le_one hma_pos).mpr (by linarith)
      have hconv_pt : (1 - t) * a + t * 0 = x := by
        have ha_ne : a ≠ 0 := ne_of_lt ha_lt0
        dsimp [t]; field_simp [ha_ne]; ring
      have hconc := hL_concave a ha_in 0 h0_in t ht0 ht1
      rw [hconv_pt] at hconc
      have hLge : t * L 0 ≤ L x := le_trans (by nlinarith [hL_nonneg a]) hconc
      have hmul := mul_le_mul_of_nonpos_left hLge hx0
      have hrhs : x * (t * L 0) = (L 0 / (-a)) * (x * (x - a)) := by
        dsimp [t]; ring
      linarith
    · push_neg at hx0
      have hxma_pos : 0 < x - a := by linarith
      let t : ℝ := (-a) / (x - a)
      have ht0 : 0 ≤ t := div_nonneg (le_of_lt hma_pos) (le_of_lt hxma_pos)
      have ht1 : t ≤ 1 := (div_le_one hxma_pos).mpr (by linarith)
      have hconv_pt : (1 - t) * a + t * x = 0 := by
        dsimp [t]; field_simp [ne_of_gt hxma_pos]; ring
      have hconc := hL_concave a ha_in x hx t ht0 ht1
      rw [hconv_pt] at hconc
      have htL : t * L x ≤ L 0 := le_trans (by nlinarith [hL_nonneg a]) hconc
      have hLle : L x ≤ (L 0 / (-a)) * (x - a) := by
        dsimp [t] at htL
        have h1 : (-a) * L x / (x - a) ≤ L 0 := by rwa [div_mul_eq_mul_div] at htL
        have h2 := (div_le_iff₀ hxma_pos).mp h1
        rw [div_mul_eq_mul_div, le_div_iff₀ hma_pos]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hLle (le_of_lt hx0)
      linarith
  have hLHS_int : IntegrableOn (fun x => x * L x) (Set.Icc a b) volume := by
    let f : ℝ × ℝ → ℝ := (Complex.measurableEquivRealProd '' K).indicator (fun p => p.1)
    have hK_img_cpt : IsCompact (Complex.measurableEquivRealProd '' K) :=
      hK.image Complex.equivRealProdCLM.continuous
    have hf_int : Integrable f volume :=
      (continuous_fst.continuousOn.integrableOn_compact hK_img_cpt).integrable_indicator
        hK_img_cpt.isClosed.measurableSet
    have h1 := hf_int.integral_prod_left
    have hinner : (fun x : ℝ => ∫ y : ℝ, f (x, y) ∂volume) = fun x => x * L x := by
      ext x
      have heq : (fun y : ℝ => f (x, y)) = (slice x).indicator (fun _ => x) := by
        ext y
        have hmem_iff : (x, y) ∈ Complex.measurableEquivRealProd '' K ↔ y ∈ slice x := by
          constructor
          · rintro ⟨z, hz, hzeq⟩
            have hz' : z = ⟨x, y⟩ := Complex.ext (congr_arg Prod.fst hzeq) (congr_arg Prod.snd hzeq)
            show (⟨x, y⟩ : ℂ) ∈ K
            rwa [← hz']
          · intro hy; exact ⟨⟨x, y⟩, hy, rfl⟩
        by_cases hy : y ∈ slice x
        · simp [f, Set.indicator_of_mem (hmem_iff.mpr hy), Set.indicator_of_mem hy]
        · simp [f, Set.indicator_of_notMem (mt hmem_iff.mp hy), Set.indicator_of_notMem hy]
      rw [heq, integral_indicator (hslice_cpt x).isClosed.measurableSet,
        setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [hinner] at h1
    exact h1.integrableOn
  have hRHS_int : IntegrableOn (fun x => (L 0 / (-a)) * (x * (x - a))) (Set.Icc a b) volume :=
    (by fun_prop : Continuous fun x => (L 0 / (-a)) * (x * (x - a))).continuousOn.integrableOn_Icc
  have hmono := setIntegral_mono_on hLHS_int hRHS_int measurableSet_Icc hpt
  rw [hint_zero] at hmono
  have hcalc : ∫ x in Set.Icc a b, (L 0 / (-a)) * (x * (x - a)) ∂volume =
      (L 0 / (6 * (-a))) * (b - a) ^ 2 * (2 * b + a) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    rw [intervalIntegral.integral_const_mul]
    have hsub_eq : (fun x : ℝ => x * (x - a)) = fun x => x ^ 2 - a * x := by ext x; ring
    rw [hsub_eq, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x : ℝ => x ^ 2).intervalIntegrable a b)
        ((by fun_prop : Continuous fun x : ℝ => a * x).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, integral_pow, integral_id]
    have ha_ne : a ≠ 0 := ne_of_lt ha_lt0
    field_simp [ha_ne]; ring
  rw [hcalc] at hmono
  have hfac_pos : 0 < (L 0 / (6 * (-a))) * (b - a) ^ 2 := by
    have hma : 0 < -a := by linarith
    have hba : 0 < b - a := by linarith
    positivity
  have h2ba : 0 ≤ 2 * b + a := nonneg_of_mul_nonneg_right hmono hfac_pos
  linarith

private lemma winternitz_dir {K : Set ℂ} (hK : IsCompact K) (hC : Convex ℝ K)
    (hI : (interior K).Nonempty) (hcent : centroid K = 0) (u : ℂ) (hu : ‖u‖ = 1) :
    let a := sInf ((fun z => (z * star u).re) '' K)
    let b := sSup ((fun z => (z * star u).re) '' K)
    a < 0 ∧ 0 < b ∧ -a ≤ 2 * b ∧ b ≤ 2 * (-a) := by
  intro a b
  have hsu : ‖star u‖ = 1 := by simpa using hu
  let K₁ : Set ℂ := (fun z => star u * z) '' K
  have hK₁ : IsCompact K₁ := hK.image (continuous_const.mul continuous_id)
  have hC₁ : Convex ℝ K₁ := by
    intro x hx y hy s t hs ht hst
    obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨s • x₀ + t • y₀, hC hx₀ hy₀ hs ht hst, ?_⟩
    simp [Complex.real_smul]; ring
  have hI₁ : (interior K₁).Nonempty := by
    obtain ⟨x, hx⟩ := hI
    have hEq : K₁ = (mulUnitEquiv (star u) hsu).toHomeomorph '' K := rfl
    rw [hEq, ← (mulUnitEquiv (star u) hsu).toHomeomorph.image_interior]
    exact ⟨star u * x, x, hx, rfl⟩
  have hcent₁ : centroid K₁ = 0 := by
    rw [centroid_mul_unit (star u) hsu hK.isClosed.measurableSet, hcent, mul_zero]
  have himg₁ : Complex.re '' K₁ = (fun z => (z * star u).re) '' K := by
    ext r; simp [K₁, mul_comm]
  have h1 := winternitz_re hK₁ hC₁ hI₁ hcent₁
  rw [himg₁] at h1
  -- Apply to -K₁ to get b ≤ 2 * (-a)
  have hneg_u : ‖(-star u : ℂ)‖ = 1 := by simpa using hsu
  let K₂ : Set ℂ := (fun z => (-star u) * z) '' K
  have hK₂ : IsCompact K₂ := hK.image (continuous_const.mul continuous_id)
  have hC₂ : Convex ℝ K₂ := by
    intro x hx y hy s t hs ht hst
    obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨s • x₀ + t • y₀, hC hx₀ hy₀ hs ht hst, ?_⟩
    simp [Complex.real_smul]; ring
  have hI₂ : (interior K₂).Nonempty := by
    obtain ⟨x, hx⟩ := hI
    have hEq : K₂ = (mulUnitEquiv (-star u) hneg_u).toHomeomorph '' K := rfl
    rw [hEq, ← (mulUnitEquiv (-star u) hneg_u).toHomeomorph.image_interior]
    exact ⟨(-star u) * x, x, hx, rfl⟩
  have hcent₂ : centroid K₂ = 0 := by
    rw [centroid_mul_unit (-star u) hneg_u hK.isClosed.measurableSet, hcent, mul_zero]
  have h2 := winternitz_re hK₂ hC₂ hI₂ hcent₂
  have himg₂ : Complex.re '' K₂ = Neg.neg '' ((fun z => (z * star u).re) '' K) := by
    ext r; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(z * star u).re, ⟨z, hz, rfl⟩, ?_⟩
      simp [mul_comm]
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(-star u) * z, ⟨z, hz, rfl⟩, ?_⟩
      simp [mul_comm]
  have hinf2 : sInf (Complex.re '' K₂) = -b := by
    rw [himg₂]
    have heq : Neg.neg '' ((fun z => (z * star u).re) '' K) = -((fun z => (z * star u).re) '' K) := by
      ext r; simp [Set.mem_neg]
    rw [heq, Real.sInf_neg]
  have hsup2 : sSup (Complex.re '' K₂) = -a := by
    rw [himg₂]
    have heq : Neg.neg '' ((fun z => (z * star u).re) '' K) = -((fun z => (z * star u).re) '' K) := by
      ext r; simp [Set.mem_neg]
    rw [heq, Real.sSup_neg]
  rw [hinf2, hsup2] at h2
  exact ⟨h1.1, h1.2.1, h1.2.2, by linarith [h2.2.2]⟩

private lemma closedBall_subset_of_width {K : Set ℂ} (hK : IsCompact K) (hC : Convex ℝ K)
    (hI : (interior K).Nonempty) (hcent : centroid K = 0) {w : ℝ} (hw : 0 < w)
    (hwidth : ∀ u : ℂ, ‖u‖ = 1 →
      w ≤ sSup ((fun z => (z * star u).re) '' K) - sInf ((fun z => (z * star u).re) '' K)) :
    Metric.closedBall (0 : ℂ) (w / 3) ⊆ K := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  by_contra hzK
  obtain ⟨f, s, t, hfK, hst, hfz⟩ :=
    geometric_hahn_banach_compact_closed hC hK (convex_singleton z) isClosed_singleton
      (Set.disjoint_singleton_right.mpr hzK)
  -- Represent real-linear functional f : StrongDual ℝ ℂ as w ↦ (w * star v).re
  let v : ℂ := ⟨f 1, f Complex.I⟩
  have hf_eq : ∀ x : ℂ, f x = (x * star v).re := by
    intro x
    have hx : x = x.re • (1 : ℂ) + x.im • Complex.I := by
      apply Complex.ext <;> simp [Complex.real_smul]
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [v]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0K : (0 : ℂ) ∈ K := interior_subset (hcent ▸ centroid_mem_interior hK hC hI)
    have h1 := hfK 0 h0K
    have h2 := hfz z rfl
    rw [hf_eq] at h1 h2
    rw [hv0] at h1 h2
    simp at h1 h2; linarith
  let u : ℂ := (‖v‖⁻¹ : ℝ) • v
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  have hwin := winternitz_dir hK hC hI hcent u hu
  have hw_u := hwidth u hu
  have hb_ge : w / 3 ≤ sSup ((fun x => (x * star u).re) '' K) := by
    dsimp only at hwin
    linarith [hwin.2.2.2]
  have hsup_le : sSup ((fun x => (x * star u).re) '' K) < (z * star u).re := by
    have hre_cpt : IsCompact ((fun x => (x * star u).re) '' K) := hK.image (by fun_prop)
    have hre_ne : ((fun x => (x * star u).re) '' K).Nonempty :=
      ⟨0, ⟨0, interior_subset (hcent ▸ centroid_mem_interior hK hC hI), by simp⟩⟩
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := hre_cpt.sSup_mem hre_ne
    rw [← hx₀_eq]
    have h1 : f x₀ < f z := lt_trans (hfK x₀ hx₀) (lt_trans hst (hfz z rfl))
    rw [hf_eq, hf_eq] at h1
    have hscale : ∀ x : ℂ, (x * star u).re = ‖v‖⁻¹ * (x * star v).re := by
      intro x; simp [u, Complex.real_smul]; ring
    dsimp only
    rw [hscale, hscale]
    exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr (norm_pos_iff.mpr hv_ne))
  have hre_le : (z * star u).re ≤ ‖z‖ := by
    calc (z * star u).re ≤ ‖z * star u‖ := Complex.re_le_norm _
      _ = ‖z‖ * ‖star u‖ := norm_mul _ _
      _ = ‖z‖ := by simp [hu]
  linarith

-- Section 5: 1-step rounding (θ₀ ∈ [π/3, 2π/3] gives aspect ratio ≤ 12)

private lemma one_step_rounding {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (hcent : centroid R = 0)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3)) :
    let S₁ := R ∩ rotateAbout 0 θ₀ '' R
    ∃ (r₁ : ℝ), 0 < r₁ ∧
      Metric.closedBall (0 : ℂ) 1 ⊆ simMap r₁ (-centroid S₁) '' S₁ ∧
      simMap r₁ (-centroid S₁) '' S₁ ⊆ Metric.closedBall (0 : ℂ) 12 ∧
      centroid (simMap r₁ (-centroid S₁) '' S₁) = 0 := by
  intro S₁
  -- Find direction u₀ minimizing width on unit circle
  let wfn : ℂ → ℝ := fun u =>
    sSup ((fun z => (z * star u).re) '' R) - sInf ((fun z => (z * star u).re) '' R)
  have hR_ne : R.Nonempty := ⟨0, interior_subset (hcent ▸ centroid_mem_interior hK hC hI)⟩
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hM0 : 0 ≤ M := le_trans (norm_nonneg hR_ne.some)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hR_ne.some_mem)
  have hwfn_cont : Continuous wfn := by
    -- Lipschitz continuity of sup and inf of (z * star u).re with constant M
    have hsup_lip : LipschitzWith ⟨M, hM0⟩ (fun u : ℂ => sSup ((fun z => (z * star u).re) '' R)) := by
      refine LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_
      rw [Real.dist_eq, abs_sub_le_iff]
      have hside : ∀ v₁ v₂ : ℂ,
          sSup ((fun z => (z * star v₁).re) '' R) - sSup ((fun z => (z * star v₂).re) '' R) ≤
            M * dist v₁ v₂ := by
        intro v₁ v₂
        have hcpt1 : IsCompact ((fun z => (z * star v₁).re) '' R) := hK.image (by fun_prop)
        have hcpt2 : IsCompact ((fun z => (z * star v₂).re) '' R) := hK.image (by fun_prop)
        obtain ⟨z₁, hz₁, hz₁_eq⟩ := hcpt1.sSup_mem (hR_ne.image _)
        rw [← hz₁_eq]
        have hle2 : (z₁ * star v₂).re ≤ sSup ((fun z => (z * star v₂).re) '' R) :=
          le_csSup hcpt2.bddAbove ⟨z₁, hz₁, rfl⟩
        have hdiff : (z₁ * star v₁).re - (z₁ * star v₂).re ≤ M * dist v₁ v₂ := by
          have h1 : (z₁ * star v₁).re - (z₁ * star v₂).re = (z₁ * star (v₁ - v₂)).re := by
            simp [mul_sub]
          rw [h1]
          calc (z₁ * star (v₁ - v₂)).re ≤ ‖z₁ * star (v₁ - v₂)‖ := Complex.re_le_norm _
            _ = ‖z₁‖ * ‖v₁ - v₂‖ := by rw [norm_mul, Complex.star_def, Complex.norm_conj]
            _ ≤ M * dist v₁ v₂ := by
              rw [dist_eq_norm]
              exact mul_le_mul_of_nonneg_right
                (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hz₁) (norm_nonneg _)
        linarith
      exact ⟨hside u₁ u₂, by rw [dist_comm]; exact hside u₂ u₁⟩
    have hinf_lip : LipschitzWith ⟨M, hM0⟩ (fun u : ℂ => sInf ((fun z => (z * star u).re) '' R)) := by
      refine LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_
      rw [Real.dist_eq, abs_sub_le_iff]
      have hside : ∀ v₁ v₂ : ℂ,
          sInf ((fun z => (z * star v₁).re) '' R) - sInf ((fun z => (z * star v₂).re) '' R) ≤
            M * dist v₁ v₂ := by
        intro v₁ v₂
        have hcpt1 : IsCompact ((fun z => (z * star v₁).re) '' R) := hK.image (by fun_prop)
        have hcpt2 : IsCompact ((fun z => (z * star v₂).re) '' R) := hK.image (by fun_prop)
        obtain ⟨z₂, hz₂, hz₂_eq⟩ := hcpt2.sInf_mem (hR_ne.image _)
        rw [← hz₂_eq]
        have hle1 : sInf ((fun z => (z * star v₁).re) '' R) ≤ (z₂ * star v₁).re :=
          csInf_le hcpt1.bddBelow ⟨z₂, hz₂, rfl⟩
        have hdiff : (z₂ * star v₁).re - (z₂ * star v₂).re ≤ M * dist v₁ v₂ := by
          have h1 : (z₂ * star v₁).re - (z₂ * star v₂).re = (z₂ * star (v₁ - v₂)).re := by
            simp [mul_sub]
          rw [h1]
          calc (z₂ * star (v₁ - v₂)).re ≤ ‖z₂ * star (v₁ - v₂)‖ := Complex.re_le_norm _
            _ = ‖z₂‖ * ‖v₁ - v₂‖ := by rw [norm_mul, Complex.star_def, Complex.norm_conj]
            _ ≤ M * dist v₁ v₂ := by
              rw [dist_eq_norm]
              exact mul_le_mul_of_nonneg_right
                (by simpa [Metric.mem_closedBall, dist_zero_right] using hM hz₂) (norm_nonneg _)
        linarith
      exact ⟨hside u₁ u₂, by rw [dist_comm]; exact hside u₂ u₁⟩
    exact hsup_lip.continuous.sub hinf_lip.continuous
  have hsphere_cpt : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  have hsphere_ne : (Metric.sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hsphere_cpt.exists_isMinOn hsphere_ne hwfn_cont.continuousOn
  have hu₀ : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere] using hu₀_mem
  let w₀ : ℝ := wfn u₀
  have hwin₀ := winternitz_dir hK hC hI hcent u₀ hu₀
  dsimp only at hwin₀
  have hw₀_pos : 0 < w₀ := by
    have hw₀_def : w₀ = sSup ((fun z => (z * star u₀).re) '' R) - sInf ((fun z => (z * star u₀).re) '' R) := rfl
    linarith [hwin₀.1, hwin₀.2.1, hw₀_def]
  have hball_R : Metric.closedBall (0 : ℂ) (w₀ / 3) ⊆ R :=
    closedBall_subset_of_width hK hC hI hcent hw₀_pos fun u hu =>
      hu₀_min (by simpa [Metric.mem_sphere] using hu)
  have hstrip_R : ∀ z ∈ R, |(z * star u₀).re| ≤ 2 * w₀ / 3 := by
    intro z hz
    have hcpt : IsCompact ((fun z => (z * star u₀).re) '' R) := hK.image (by fun_prop)
    have hle : (z * star u₀).re ≤ sSup ((fun z => (z * star u₀).re) '' R) :=
      le_csSup hcpt.bddAbove ⟨z, hz, rfl⟩
    have hge : sInf ((fun z => (z * star u₀).re) '' R) ≤ (z * star u₀).re :=
      csInf_le hcpt.bddBelow ⟨z, hz, rfl⟩
    rw [abs_le]
    have hw₀_def : w₀ = sSup ((fun z => (z * star u₀).re) '' R) - sInf ((fun z => (z * star u₀).re) '' R) := rfl
    exact ⟨by linarith [hwin₀.2.2.1, hw₀_def], by linarith [hwin₀.2.2.2, hw₀_def]⟩
  -- Check S₁ contains closedBall 0 (w₀ / 3) and is contained in closedBall 0 (4 * w₀ / 3)
  have hball_S₁ : Metric.closedBall (0 : ℂ) (w₀ / 3) ⊆ S₁ := by
    intro z hz
    refine ⟨hball_R hz, rotateAbout 0 (-θ₀) z, hball_R ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz ⊢
      have hd := (rotateAbout_isometry 0 (-θ₀)).dist_eq z 0
      rw [rotateAbout_self] at hd
      exact hd.trans_le hz
    · have h := rotateAbout_neg_rotateAbout 0 (-θ₀) z
      simpa only [neg_neg] using h
  have houter_S₁ : S₁ ⊆ Metric.closedBall (0 : ℂ) (4 * w₀ / 3) := by
    intro z ⟨hz1, w, hwR, hwz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    let p : ℂ := z * star u₀
    have hp_norm : ‖p‖ = ‖z‖ := by simp [p, norm_mul, hu₀]
    have hx : |p.re| ≤ 2 * w₀ / 3 := hstrip_R z hz1
    have hw_eq : w * star u₀ = Complex.exp ((-θ₀ : ℂ) * Complex.I) * p := by
      have hback : w = rotateAbout 0 (-θ₀) z := by rw [← hwz, rotateAbout_neg_rotateAbout]
      rw [hback]; simp [rotateAbout, p]; ring
    have hx' : |(w * star u₀).re| ≤ 2 * w₀ / 3 := hstrip_R w hwR
    rw [hw_eq] at hx'
    have hre_rot : (Complex.exp ((-θ₀ : ℂ) * Complex.I) * p).re =
        Real.cos θ₀ * p.re + Real.sin θ₀ * p.im := by
      have hexp : Complex.exp ((-θ₀ : ℂ) * Complex.I) =
          ⟨Real.cos θ₀, -Real.sin θ₀⟩ := by
        rw [show (-θ₀ : ℂ) * Complex.I = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]
        apply Complex.ext
        · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
        · simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [hexp]; simp [Complex.mul_re]
    rw [hre_rot] at hx'
    have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin θ₀ := by
      by_cases hle : θ₀ ≤ Real.pi / 2
      · have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos]) hle hθ₀.1
        rwa [Real.sin_pi_div_three] at h1
      · push_neg at hle
        have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hθ₀.2]) (by linarith) (show Real.pi / 3 ≤ Real.pi - θ₀ by linarith [hθ₀.2])
        rwa [Real.sin_pi_div_three, Real.sin_pi_sub] at h1
    have hcos_le : |Real.cos θ₀| ≤ 1 / 2 := by
      rw [abs_le]
      have h1 : Real.cos θ₀ ≤ Real.cos (Real.pi / 3) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [hθ₀.2, Real.pi_pos]) hθ₀.1
      have h2 : Real.cos (2 * Real.pi / 3) ≤ Real.cos θ₀ :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hθ₀.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hθ₀.2
      rw [Real.cos_pi_div_three] at h1
      have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [hcos23] at h2
      exact ⟨h2, h1⟩
    have hsin_pos : 0 < Real.sin θ₀ := lt_of_lt_of_le (by positivity) hsin_ge
    have hy_bound : Real.sin θ₀ * |p.im| ≤ w₀ := by
      have htri : |Real.sin θ₀ * p.im| ≤ |Real.cos θ₀ * p.re + Real.sin θ₀ * p.im| + |Real.cos θ₀ * p.re| := by
        have h1 : Real.sin θ₀ * p.im = (Real.cos θ₀ * p.re + Real.sin θ₀ * p.im) - Real.cos θ₀ * p.re := by ring
        conv_lhs => rw [h1]
        exact abs_sub _ _
      rw [abs_mul, abs_of_pos hsin_pos] at htri
      rw [abs_mul] at htri
      have hcm : |Real.cos θ₀| * |p.re| ≤ (1 / 2) * (2 * w₀ / 3) :=
        mul_le_mul hcos_le hx (abs_nonneg _) (by norm_num)
      linarith
    have hy_sq : p.im ^ 2 ≤ (4 / 3) * w₀ ^ 2 := by
      have h1 : (Real.sqrt 3 / 2) * |p.im| ≤ w₀ :=
        le_trans (mul_le_mul_of_nonneg_right hsin_ge (abs_nonneg _)) hy_bound
      have h2 : ((Real.sqrt 3 / 2) * |p.im|) ^ 2 ≤ w₀ ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs] at h2
      linarith
    have hx_sq : p.re ^ 2 ≤ (4 / 9) * w₀ ^ 2 := by
      have h1 : |p.re| ^ 2 ≤ (2 * w₀ / 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at h1; linarith
    rw [← hp_norm, Complex.norm_def, Complex.normSq_apply]
    have hsum : p.re * p.re + p.im * p.im ≤ (4 * w₀ / 3) ^ 2 := by nlinarith
    calc Real.sqrt (p.re * p.re + p.im * p.im)
        ≤ Real.sqrt ((4 * w₀ / 3) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 4 * w₀ / 3 := Real.sqrt_sq (by linarith)
  -- Now S₁ is compact, convex, nonempty interior, contains closedBall 0 (w₀/3), ⊆ closedBall 0 (4*w₀/3)
  have hS₁_K : IsCompact S₁ := hK.inter_right (rotateAbout_compact 0 θ₀ hK).isClosed
  have hS₁_C : Convex ℝ S₁ := hC.inter (rotateAbout_convex 0 θ₀ hC)
  have hS₁_I : (interior S₁).Nonempty := by
    have h0 : (0 : ℂ) ∈ interior S₁ :=
      interior_mono hball_S₁ (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by positivity)))
    exact ⟨0, h0⟩
  have hc₁_mem : centroid S₁ ∈ S₁ := interior_subset (centroid_mem_interior hS₁_K hS₁_C hS₁_I)
  have hc₁_norm : ‖centroid S₁‖ ≤ 4 * w₀ / 3 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using houter_S₁ hc₁_mem
  -- Translate S₁ by -centroid S₁ and apply Winternitz to get closedBall (centroid S₁) (2*w₀/9) ⊆ S₁
  let S₁' : Set ℂ := (fun z => z + (-centroid S₁)) '' S₁
  have hS₁'_K : IsCompact S₁' := hS₁_K.image (continuous_add_right _)
  have hS₁'_C : Convex ℝ S₁' := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨a • x₀ + b • y₀, hS₁_C hx₀ hy₀ ha hb hab, ?_⟩
    simp only [Complex.real_smul]
    have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination (-centroid S₁) * h1.symm
  have hS₁'_I : (interior S₁').Nonempty := by
    obtain ⟨x, hx⟩ := hS₁_I
    have hEq : S₁' = (Homeomorph.addRight (-centroid S₁)) '' S₁ := rfl
    rw [hEq, ← (Homeomorph.addRight (-centroid S₁)).image_interior]
    exact ⟨x + (-centroid S₁), x, hx, rfl⟩
  have hS₁_vol_pos : 0 < volume S₁ :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hS₁_I) (measure_mono interior_subset)
  have hS₁'_cent : centroid S₁' = 0 := by
    rw [centroid_add_right (-centroid S₁) hS₁_K.isClosed.measurableSet hS₁_vol_pos
      hS₁_K.measure_lt_top (continuous_id.continuousOn.integrableOn_compact hS₁_K)]
    abel
  have hS₁'_width : ∀ u : ℂ, ‖u‖ = 1 →
      2 * w₀ / 3 ≤ sSup ((fun z => (z * star u).re) '' S₁') - sInf ((fun z => (z * star u).re) '' S₁') := by
    intro u hu
    have h1 : (w₀ / 3 : ℝ) • u + (-centroid S₁) ∈ S₁' := by
      refine ⟨(w₀ / 3 : ℝ) • u, hball_S₁ ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
    have h2 : (-(w₀ / 3) : ℝ) • u + (-centroid S₁) ∈ S₁' := by
      refine ⟨(-(w₀ / 3) : ℝ) • u, hball_S₁ ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity), hu, mul_one]
    have hcpt : IsCompact ((fun z => (z * star u).re) '' S₁') := hS₁'_K.image (by fun_prop)
    have hsup := le_csSup hcpt.bddAbove ⟨_, h1, rfl⟩
    have hinf := csInf_le hcpt.bddBelow ⟨_, h2, rfl⟩
    have huu : (u * star u).re = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    have hcalc1 : (((w₀ / 3 : ℝ) • u + (-centroid S₁)) * star u).re = w₀ / 3 + (-centroid S₁ * star u).re := by
      rw [add_mul, Complex.add_re, Complex.real_smul, mul_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, huu]; ring
    have hcalc2 : (((-(w₀ / 3) : ℝ) • u + (-centroid S₁)) * star u).re = -(w₀ / 3) + (-centroid S₁ * star u).re := by
      rw [add_mul, Complex.add_re, Complex.real_smul, mul_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, huu]; ring
    dsimp only at hsup hinf
    rw [hcalc1] at hsup; rw [hcalc2] at hinf
    linarith
  have hball_S₁' : Metric.closedBall (0 : ℂ) (2 * w₀ / 9) ⊆ S₁' := by
    have h := closedBall_subset_of_width hS₁'_K hS₁'_C hS₁'_I hS₁'_cent (by positivity) hS₁'_width
    rwa [show 2 * w₀ / 3 / 3 = 2 * w₀ / 9 by ring] at h
  have houter_S₁' : S₁' ⊆ Metric.closedBall (0 : ℂ) (8 * w₀ / 3) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz_norm : ‖z‖ ≤ 4 * w₀ / 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using houter_S₁ hz
    calc ‖z + (-centroid S₁)‖ ≤ ‖z‖ + ‖-centroid S₁‖ := norm_add_le _ _
      _ = ‖z‖ + ‖centroid S₁‖ := by rw [norm_neg]
      _ ≤ 4 * w₀ / 3 + 4 * w₀ / 3 := add_le_add hz_norm hc₁_norm
      _ = 8 * w₀ / 3 := by ring
  let r₁ : ℝ := (2 * w₀ / 9)⁻¹
  have hr₁_pos : 0 < r₁ := inv_pos.mpr (by positivity)
  refine ⟨r₁, hr₁_pos, ?_, ?_, ?_⟩
  · intro z hz
    rw [simMap_eq_comp]
    refine ⟨(2 * w₀ / 9) • z, hball_S₁' ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    · dsimp only [r₁]; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  · intro z hz
    rw [simMap_eq_comp] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt hr₁_pos)]
    have hw_norm : ‖w‖ ≤ 8 * w₀ / 3 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using houter_S₁' hw
    dsimp [r₁]
    have : (2 * w₀ / 9)⁻¹ * (8 * w₀ / 3) = 12 := by field_simp [ne_of_gt hw₀_pos]; ring
    nlinarith
  · rw [simMap_eq_comp, centroid_smul_pos hr₁_pos hS₁'_K.isClosed.measurableSet, hS₁'_cent, smul_zero]

-- Section 6: Ideal dyadic symmetrization and quantitative perturbation stability

private lemma norm_exp_I_sub_le (θ α : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)‖ ≤ |θ - α| := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I) =
      Complex.exp ((α : ℂ) * Complex.I) * (Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let t : ℝ := θ - α
  have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (t / 2)) ^ 2 := by
    rw [Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im,
      Complex.mul_im, zero_add, Complex.one_im, sub_zero]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (t / 2)
      linarith
    have hsin : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2)
      rwa [show 2 * (t / 2) = t by ring] at this
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [hcos, hsin]
    linear_combination 4 * Real.sin (t / 2) ^ 2 * hsc
  have hle : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
    have h2 : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
      rw [hsq]; simp [mul_pow, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * |Real.sin (t / 2)|)).mp h2
  rw [hle]
  have habs := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
  linarith

private lemma regular_gon_inradius {K : Set ℂ} (hK : IsCompact K) (hC : Convex ℝ K)
    (h0 : (0 : ℂ) ∈ K) {m : ℕ} (hm : 2 ≤ m)
    (hinv : ∀ z ∈ K, rotateAbout 0 (2 * Real.pi / (2 : ℝ) ^ m) z ∈ K) :
    let R := sSup (norm '' K)
    Metric.closedBall (0 : ℂ) (R * Real.cos (Real.pi / (2 : ℝ) ^ m)) ⊆ K ∧
      K ⊆ Metric.closedBall (0 : ℂ) R := by
  intro R
  have hK_ne : K.Nonempty := ⟨0, h0⟩
  have hnorm_cpt : IsCompact (norm '' K) := hK.image continuous_norm
  obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hnorm_cpt.sSup_mem (hK_ne.image _)
  have hR_eq : R = ‖z₀‖ := hz₀_eq.symm
  have houter : K ⊆ Metric.closedBall (0 : ℂ) R := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_csSup hnorm_cpt.bddAbove ⟨z, hz, rfl⟩
  refine ⟨?_, houter⟩
  let φ : ℝ := 2 * Real.pi / (2 : ℝ) ^ m
  have h2m_ge : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    have h : (4 : ℕ) ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    exact_mod_cast h
  have hφ_pos : 0 < φ := by positivity
  have hφ_le : φ ≤ Real.pi / 2 := by
    dsimp [φ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  -- Rotational invariance for any integer multiple of φ
  have hinv_nat : ∀ (n : ℕ) (z : ℂ), z ∈ K → rotateAbout 0 ((n : ℝ) * φ) z ∈ K := by
    intro n
    induction n with
    | zero => intro z hz; simpa [rotateAbout] using hz
    | succ n ih =>
      intro z hz
      have h1 : rotateAbout 0 (((n + 1 : ℕ) : ℝ) * φ) z =
          rotateAbout 0 φ (rotateAbout 0 ((n : ℝ) * φ) z) := by
        rw [rotateAbout_add]; congr 1; push_cast; ring
      rw [h1]
      exact hinv _ (ih z hz)
  have hinv_int : ∀ (k : ℤ) (z : ℂ), z ∈ K → rotateAbout 0 ((k : ℝ) * φ) z ∈ K := by
    intro k z hz
    -- Reduce k mod 2^m to a natural number
    let N : ℕ := 2 ^ m
    have hN_pos : 0 < (N : ℤ) := by positivity
    let r : ℕ := (k % (N : ℤ)).toNat
    have hr_eq : (r : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hN_pos))
    have hdiv : k = (k / (N : ℤ)) * (N : ℤ) + (r : ℤ) := by
      rw [hr_eq, mul_comm]; exact (Int.mul_ediv_add_emod k (N : ℤ)).symm
    have hrot_eq : rotateAbout 0 ((k : ℝ) * φ) z = rotateAbout 0 ((r : ℝ) * φ) z := by
      simp only [rotateAbout, zero_add, sub_zero]
      congr 1
      have h1 : (((k : ℝ) * φ : ℝ) : ℂ) * Complex.I =
          (((r : ℝ) * φ : ℝ) : ℂ) * Complex.I + ((k / (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hkR : (k : ℝ) = ((k / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
        have hNφ : (N : ℝ) * φ = 2 * Real.pi := by
          dsimp [N, φ]; push_cast; field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
        have hmulR : (k : ℝ) * φ = (r : ℝ) * φ + ((k / (N : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hkR]; linear_combination ((k / (N : ℤ) : ℤ) : ℝ) * hNφ
        push_cast [hmulR]; ring
      rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hrot_eq]
    exact hinv_nat r z hz
  -- Now take any w with ‖w‖ ≤ R * cos (φ / 2)
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  by_cases hw0 : w = 0
  · rwa [hw0]
  · have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hcos_pos : 0 < Real.cos (Real.pi / (2 : ℝ) ^ m) :=
      Real.cos_pos_of_mem_Ioo ⟨by
          have h1 : Real.pi / (2 : ℝ) ^ m = φ / 2 := by dsimp [φ]; ring
          linarith [hφ_pos, hφ_le, Real.pi_pos],
        by have h1 : Real.pi / (2 : ℝ) ^ m = φ / 2 := by dsimp [φ]; ring
           linarith [hφ_le, Real.pi_pos]⟩
    have hR_pos : 0 < R := by
      by_contra hle
      have h1 : R * Real.cos (Real.pi / (2 : ℝ) ^ m) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (le_of_lt hcos_pos)
      linarith
    have hz₀_ne : z₀ ≠ 0 := by rw [← norm_pos_iff, ← hR_eq]; exact hR_pos
    let γ : ℝ := Complex.arg (w / z₀)
    let k : ℤ := ⌊γ / φ⌋
    let β : ℝ := γ - (k : ℝ) * φ
    have hβ_nonneg : 0 ≤ β := by
      dsimp [β, k]; have := (le_div_iff₀ hφ_pos).mp (Int.floor_le (γ / φ)); linarith
    have hβ_lt : β < φ := by
      dsimp [β, k]; have := (div_lt_iff₀ hφ_pos).mp (Int.lt_floor_add_one (γ / φ)); linarith
    let v₁ : ℂ := rotateAbout 0 ((k : ℝ) * φ) z₀
    let v₂ : ℂ := rotateAbout 0 (((k + 1 : ℤ) : ℝ) * φ) z₀
    have hv₁ : v₁ ∈ K := hinv_int k z₀ hz₀_mem
    have hv₂ : v₂ ∈ K := hinv_int (k + 1) z₀ hz₀_mem
    have hs1 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ_nonneg (by linarith)
    have hs2 : 0 < Real.sin (φ - β) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hden_pos : 0 < Real.sin β + Real.sin (φ - β) := by linarith
    let t : ℝ := Real.sin β / (Real.sin β + Real.sin (φ - β))
    have ht0 : 0 ≤ t := div_nonneg hs1 (le_of_lt hden_pos)
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    let p : ℂ := (1 - t) • v₁ + t • v₂
    have hp_mem : p ∈ K := hC hv₁ hv₂ (sub_nonneg.mpr ht1) ht0 (by ring)
    -- Compute p as a positive real multiple of w
    let c_ratio : ℝ := Real.sin φ / (Real.sin β + Real.sin (φ - β))
    have hcos_half : Real.cos (φ / 2) ≤ c_ratio := by
      dsimp [c_ratio]
      rw [le_div_iff₀ hden_pos]
      have hsum : Real.sin β + Real.sin (φ - β) = 2 * Real.sin (φ / 2) * Real.cos (β - φ / 2) := by
        have := Real.sin_add_sin β (φ - β)
        rw [show (β + (φ - β)) / 2 = φ / 2 by ring,
          show (β - (φ - β)) / 2 = β - φ / 2 by ring] at this
        exact this
      have hsinφ : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
        have := Real.sin_two_mul (φ / 2)
        rwa [show 2 * (φ / 2) = φ by ring] at this
      rw [hsum, hsinφ]
      have hsin_hpos : 0 < Real.sin (φ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hcos_hpos : 0 < Real.cos (φ / 2) := by
        rw [show φ / 2 = Real.pi / (2 : ℝ) ^ m by dsimp [φ]; ring]; exact hcos_pos
      have hcos_le1 : Real.cos (β - φ / 2) ≤ 1 := Real.cos_le_one _
      have hprod_le : 2 * Real.sin (φ / 2) * Real.cos (β - φ / 2) ≤ 2 * Real.sin (φ / 2) := by
        nlinarith
      nlinarith
    have hφ2_eq : φ / 2 = Real.pi / (2 : ℝ) ^ m := by dsimp [φ]; ring
    have hc_pos : 0 < c_ratio := lt_of_lt_of_le (by rw [← hφ2_eq] at hcos_pos; exact hcos_pos) hcos_half
    -- Show p = (c_ratio * R / ‖w‖) • w
    have hp_eq : p = (c_ratio * R / ‖w‖) • w := by
      have hpolar : Complex.exp ((γ : ℂ) * Complex.I) * z₀ = (R / ‖w‖ : ℂ) * w := by
        have hu_ne : w / z₀ ≠ 0 := div_ne_zero hw0 hz₀_ne
        have h := Complex.norm_mul_exp_arg_mul_I (w / z₀)
        have hnorm_div : ‖w / z₀‖ = ‖w‖ / R := by rw [norm_div, hR_eq]
        rw [hnorm_div] at h
        have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
        have hw_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hwnorm_pos)
        dsimp [γ]
        have h1 : ((‖w‖ / R : ℝ) : ℂ) * Complex.exp ((Complex.arg (w / z₀) : ℂ) * Complex.I) = w / z₀ := h
        push_cast at h1
        have h2 := congr_arg (fun x : ℂ => (R : ℂ) / (‖w‖ : ℂ) * x * z₀) h1
        field_simp [hR_ne, hw_ne, hz₀_ne] at h2 ⊢
        linear_combination h2
      have hv_comb : (1 - t : ℂ) + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
          (c_ratio : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
            Complex.mul_re, Complex.ofReal_im, Complex.exp_mul_I, Complex.cos_ofReal_re,
            Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
            mul_one, sub_self, add_zero, Complex.mul_im, zero_add, zero_mul, sub_zero]
          dsimp [t, c_ratio]
          have hadd := Real.sin_add (φ - β) β
          rw [show φ - β + β = φ by ring] at hadd
          have hcos_sub := Real.cos_sub φ β
          have hsin_sub := Real.sin_sub φ β
          have hsc := Real.sin_sq_add_cos_sq β
          field_simp [ne_of_gt hden_pos]
          nlinarith
        · simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.ofReal_im,
            Complex.mul_im, Complex.ofReal_re, Complex.exp_mul_I, Complex.cos_ofReal_re,
            Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
            mul_one, sub_self, add_zero, Complex.cos_ofReal_im, Complex.mul_re, zero_add,
            zero_mul, sub_zero]
          dsimp [t, c_ratio]
          field_simp [ne_of_gt hden_pos]
      have hv₁_eq : v₁ = Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) * z₀ := by
        dsimp [v₁, rotateAbout]; ring
      have hv₂_eq : v₂ = Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((φ : ℂ) * Complex.I) * z₀ := by
        simp only [v₂, rotateAbout, zero_add, sub_zero]
        rw [← Complex.exp_add]; congr 2; push_cast; ring
      dsimp [p]
      rw [hv₁_eq, hv₂_eq]
      have hfactor : ((1 - t : ℝ) : ℂ) * (Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) * z₀) +
          (t : ℂ) * (Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((φ : ℂ) * Complex.I) * z₀) =
          (((1 - t : ℂ) + (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
            Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I)) * z₀ := by
        push_cast; ring
      rw [hfactor, hv_comb]
      have hexp_sum : Complex.exp ((β : ℂ) * Complex.I) *
          Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((γ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; dsimp [β]; push_cast; ring
      calc ((c_ratio : ℂ) * Complex.exp ((β : ℂ) * Complex.I) *
            Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I)) * z₀
          = (c_ratio : ℂ) * ((Complex.exp ((β : ℂ) * Complex.I) *
              Complex.exp ((((k : ℝ) * φ : ℝ) : ℂ) * Complex.I)) * z₀) := by ring
        _ = (c_ratio : ℂ) * (Complex.exp ((γ : ℂ) * Complex.I) * z₀) := by rw [hexp_sum]
        _ = (c_ratio : ℂ) * ((R / ‖w‖ : ℂ) * w) := by rw [hpolar]
        _ = ((c_ratio * R / ‖w‖ : ℝ) : ℂ) * w := by push_cast; ring
    let lam : ℝ := c_ratio * R / ‖w‖
    have hlam_ge1 : 1 ≤ lam := by
      dsimp [lam]
      rw [one_le_div hwnorm_pos]
      calc ‖w‖ ≤ R * Real.cos (Real.pi / (2 : ℝ) ^ m) := hw
        _ = R * Real.cos (φ / 2) := by rw [hφ2_eq]
        _ ≤ R * c_ratio := mul_le_mul_of_nonneg_left hcos_half (le_of_lt hR_pos)
        _ = c_ratio * R := mul_comm _ _
    have hlam_pos : 0 < lam := lt_of_lt_of_le one_pos hlam_ge1
    have hw_combo : (1 - lam⁻¹) • (0 : ℂ) + lam⁻¹ • p = w := by
      rw [smul_zero, zero_add, hp_eq, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam_pos), one_smul]
    rw [← hw_combo]
    exact hC h0 hp_mem (sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam_ge1))
      (inv_nonneg.mpr (le_of_lt hlam_pos)) (by ring)

-- Section 7: Multiplicative closeness `Close η A B` and one-step perturbation bound

private def Close (η : ℝ) (A B : Set ℂ) : Prop :=
  (∀ z ∈ B, (1 - η) • z ∈ A) ∧ (∀ z ∈ A, (1 - η) • z ∈ B)

private lemma close_mono {η₁ η₂ : ℝ} (h12 : η₁ ≤ η₂) (hη₂ : η₂ ≤ 1)
    {A B : Set ℂ} (hA : Convex ℝ A) (hB : Convex ℝ B) (h0A : (0 : ℂ) ∈ A) (h0B : (0 : ℂ) ∈ B)
    (h : Close η₁ A B) : Close η₂ A B := by
  have h01 : 0 ≤ 1 - η₂ := sub_nonneg.mpr hη₂
  have hscale : ∀ {S : Set ℂ}, Convex ℝ S → (0 : ℂ) ∈ S → ∀ z : ℂ,
      (1 - η₁) • z ∈ S → (1 - η₂) • z ∈ S := by
    intro S hS h0S z hz
    by_cases hη₂1 : η₂ = 1
    · simpa [hη₂1] using h0S
    · have h1pos : 0 < 1 - η₁ := by linarith [lt_of_le_of_ne hη₂ hη₂1]
      let t : ℝ := (1 - η₂) / (1 - η₁)
      have ht0 : 0 ≤ t := div_nonneg h01 (le_of_lt h1pos)
      have ht1 : t ≤ 1 := (div_le_one h1pos).mpr (by linarith)
      have hcomb := hS h0S hz (a := 1 - t) (b := t) (sub_nonneg.mpr ht1) ht0 (by ring)
      rw [smul_zero, zero_add, smul_smul] at hcomb
      have heq : t * (1 - η₁) = 1 - η₂ := div_mul_cancel₀ _ (ne_of_gt h1pos)
      rwa [heq] at hcomb
  exact ⟨fun z hz => hscale hA h0A z (h.1 z hz), fun z hz => hscale hB h0B z (h.2 z hz)⟩

private lemma close_inter {η₁ η₂ : ℝ} (hη₁ : η₁ ≤ 1) (hη₂ : η₂ ≤ 1)
    {A₁ A₂ B₁ B₂ : Set ℂ} (hA₁ : Convex ℝ A₁) (hA₂ : Convex ℝ A₂)
    (hB₁ : Convex ℝ B₁) (hB₂ : Convex ℝ B₂)
    (h0A₁ : (0 : ℂ) ∈ A₁) (h0A₂ : (0 : ℂ) ∈ A₂) (h0B₁ : (0 : ℂ) ∈ B₁) (h0B₂ : (0 : ℂ) ∈ B₂)
    (h1 : Close η₁ A₁ B₁) (h2 : Close η₂ A₂ B₂) :
    Close (max η₁ η₂) (A₁ ∩ A₂) (B₁ ∩ B₂) := by
  have h1' := close_mono (le_max_left η₁ η₂) (max_le hη₁ hη₂) hA₁ hB₁ h0A₁ h0B₁ h1
  have h2' := close_mono (le_max_right η₁ η₂) (max_le hη₁ hη₂) hA₂ hB₂ h0A₂ h0B₂ h2
  exact ⟨fun z hz => ⟨h1'.1 z hz.1, h2'.1 z hz.2⟩, fun z hz => ⟨h1'.2 z hz.1, h2'.2 z hz.2⟩⟩

private lemma centroid_norm_of_close {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    {A B : Set ℂ} (hKA : IsCompact A) (hCA : Convex ℝ A) (hKB : IsCompact B) (hCB : Convex ℝ B)
    (hB_in : Metric.closedBall (0 : ℂ) 1 ⊆ B) (hB_out : B ⊆ Metric.closedBall (0 : ℂ) 12)
    (hcentB : centroid B = 0) (hcl : Close η A B) :
    ‖centroid A‖ ≤ 21000 * η := by
  have h0B : (0 : ℂ) ∈ B := hB_in (Metric.mem_closedBall_self (by norm_num))
  have hA_in : Metric.closedBall (0 : ℂ) (3 / 4) ⊆ A := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 : (1 - η)⁻¹ • z ∈ B := hB_in <| by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have := hcl.1 _ h1
    rwa [smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at this
  have h0A : (0 : ℂ) ∈ A := hA_in (Metric.mem_closedBall_self (by norm_num))
  have hA_out : A ⊆ Metric.closedBall (0 : ℂ) 16 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hB_out (hcl.2 z hz)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    nlinarith
  have hB_vol_pos : 0 < volume B :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume 0 one_pos)
      (measure_mono (Metric.ball_subset_closedBall.trans hB_in))
  have hintB0 : ∫ z in B, z ∂volume = 0 := by
    have hv : (volume B).toReal ≠ 0 :=
      ne_of_gt (ENNReal.toReal_pos (ne_of_gt hB_vol_pos) (ne_of_lt hKB.measure_lt_top))
    have := hcentB; unfold centroid at this
    exact (smul_eq_zero.mp this).resolve_left (inv_ne_zero hv)
  have hvol_sdiff : ∀ {S T : Set ℂ} {R : ℝ}, 0 < R → IsCompact S → Convex ℝ S → (0 : ℂ) ∈ S →
      S ⊆ Metric.closedBall (0 : ℂ) R → (∀ z ∈ S, (1 - η) • z ∈ T) →
      (volume (S \ T)).toReal ≤ 2 * η * R ^ 2 * Real.pi := by
    intro S T R hR hKS hCS h0S hS_out hsub
    have hsub_S : (fun z : ℂ => (1 - η) • z) '' S ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      have := hCS h0S hz (a := η) (b := 1 - η) hη0 (by linarith) (by ring)
      simpa using this
    have hsub_T : (fun z : ℂ => (1 - η) • z) '' S ⊆ T := by
      rintro _ ⟨z, hz, rfl⟩; exact hsub z hz
    have hdiff_sub : S \ T ⊆ S \ ((fun z : ℂ => (1 - η) • z) '' S) :=
      Set.diff_subset_diff_right hsub_T
    have hmeas_smul : MeasurableSet ((fun z : ℂ => (1 - η) • z) '' S) :=
      (hKS.image (continuous_const_smul (1 - η))).isClosed.measurableSet
    have hvol_diff : volume (S \ T) ≤ volume S - volume ((fun z : ℂ => (1 - η) • z) '' S) := by
      calc volume (S \ T) ≤ volume (S \ ((fun z : ℂ => (1 - η) • z) '' S)) := measure_mono hdiff_sub
        _ = volume S - volume ((fun z : ℂ => (1 - η) • z) '' S) :=
          measure_diff hsub_S hmeas_smul.nullMeasurableSet
            (ne_of_lt (lt_of_le_of_lt (measure_mono hsub_S) hKS.measure_lt_top))
    rw [volume_smul_pos (by linarith : 0 < 1 - η) S] at hvol_diff
    have htr := ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt tsub_le_self hKS.measure_lt_top)) hvol_diff
    rw [ENNReal.toReal_sub_of_le (by
      calc ENNReal.ofReal ((1 - η) ^ 2) * volume S ≤ 1 * volume S := by
            gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = volume S := one_mul _) (ne_of_lt hKS.measure_lt_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at htr
    have hvol_S_le : (volume S).toReal ≤ R ^ 2 * Real.pi := by
      have hm := ENNReal.toReal_mono (ne_of_lt ((isCompact_closedBall (0 : ℂ) R).measure_lt_top (μ := volume)))
        (measure_mono hS_out)
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (le_of_lt hR), ENNReal.coe_toReal, NNReal.coe_real_pi] at hm
      exact hm
    have h1 : (volume S).toReal - (1 - η) ^ 2 * (volume S).toReal =
        (2 * η - η ^ 2) * (volume S).toReal := by ring
    rw [h1] at htr
    nlinarith [sq_nonneg η, ENNReal.toReal_nonneg (a := volume S)]
  have hAB : (volume (A \ B)).toReal ≤ 2 * η * 16 ^ 2 * Real.pi :=
    hvol_sdiff (by norm_num) hKA hCA h0A hA_out hcl.2
  have hBA : (volume (B \ A)).toReal ≤ 2 * η * 12 ^ 2 * Real.pi :=
    hvol_sdiff (by norm_num) hKB hCB h0B hB_out hcl.1
  have hsplitA : ∫ z in A, z ∂volume = (∫ z in A ∩ B, z ∂volume) + (∫ z in A \ B, z ∂volume) := by
    have hU : A = (A ∩ B) ∪ (A \ B) := (Set.inter_union_sdiff A B).symm
    conv_lhs => rw [hU]
    exact setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right)
      (hKA.isClosed.measurableSet.diff hKB.isClosed.measurableSet)
      ((continuous_id.continuousOn.integrableOn_compact hKA).mono_set Set.inter_subset_left)
      ((continuous_id.continuousOn.integrableOn_compact hKA).mono_set Set.sdiff_subset)
  have hsplitB : ∫ z in B, z ∂volume = (∫ z in A ∩ B, z ∂volume) + (∫ z in B \ A, z ∂volume) := by
    have hU : B = (A ∩ B) ∪ (B \ A) := by
      rw [Set.inter_comm]; exact (Set.inter_union_sdiff B A).symm
    conv_lhs => rw [hU]
    exact setIntegral_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
      (hKB.isClosed.measurableSet.diff hKA.isClosed.measurableSet)
      ((continuous_id.continuousOn.integrableOn_compact hKB).mono_set Set.inter_subset_right)
      ((continuous_id.continuousOn.integrableOn_compact hKB).mono_set Set.sdiff_subset)
  have hintA_eq : ∫ z in A, z ∂volume = (∫ z in A \ B, z ∂volume) - (∫ z in B \ A, z ∂volume) := by
    rw [hintB0] at hsplitB
    rw [hsplitA]
    linear_combination -hsplitB
  have hnorm_AB : ‖∫ z in A \ B, z ∂volume‖ ≤ 16 * (volume (A \ B)).toReal := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := A \ B)
      (f := fun z : ℂ => z) (C := 16)
      (lt_of_le_of_lt (measure_mono Set.diff_subset) hKA.measure_lt_top)
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hA_out hz.1)
    simpa [Measure.real, mul_comm] using h1
  have hnorm_BA : ‖∫ z in B \ A, z ∂volume‖ ≤ 12 * (volume (B \ A)).toReal := by
    have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := B \ A)
      (f := fun z : ℂ => z) (C := 12)
      (lt_of_le_of_lt (measure_mono Set.diff_subset) hKB.measure_lt_top)
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hB_out hz.1)
    simpa [Measure.real, mul_comm] using h1
  have hnorm_intA : ‖∫ z in A, z ∂volume‖ ≤ 11648 * Real.pi * η := by
    rw [hintA_eq]
    calc ‖(∫ z in A \ B, z ∂volume) - (∫ z in B \ A, z ∂volume)‖
        ≤ ‖∫ z in A \ B, z ∂volume‖ + ‖∫ z in B \ A, z ∂volume‖ := norm_sub_le _ _
      _ ≤ 16 * (volume (A \ B)).toReal + 12 * (volume (B \ A)).toReal := add_le_add hnorm_AB hnorm_BA
      _ ≤ 16 * (2 * η * 16 ^ 2 * Real.pi) + 12 * (2 * η * 12 ^ 2 * Real.pi) := by linarith
      _ = 11648 * Real.pi * η := by ring
  have hvolA_ge : (9 / 16 : ℝ) * Real.pi ≤ (volume A).toReal := by
    have hm := ENNReal.toReal_mono (ne_of_lt (hKA.measure_lt_top (μ := volume))) (measure_mono (μ := volume) hA_in)
    rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal, NNReal.coe_real_pi] at hm
    norm_num at hm
    linarith
  have hvolA_pos : 0 < (volume A).toReal := lt_of_lt_of_le (by positivity) hvolA_ge
  unfold centroid
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvolA_pos)),
    inv_mul_le_iff₀ hvolA_pos]
  nlinarith [Real.pi_pos]

private lemma close_rotate_step {η δ : ℝ} (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ)
    (hsmall : 100000 * (η + δ) ≤ 1 / 4)
    {A B : Set ℂ} (hKA : IsCompact A) (hCA : Convex ℝ A) (hKB : IsCompact B) (hCB : Convex ℝ B)
    (hB_in : Metric.closedBall (0 : ℂ) 1 ⊆ B) (hB_out : B ⊆ Metric.closedBall (0 : ℂ) 12)
    (hcentB : centroid B = 0) (hcl : Close η A B) {θ α : ℝ} (hθα : |θ - α| ≤ δ) :
    Close (100000 * (η + δ))
      (A ∩ rotateAbout (centroid A) θ '' A)
      (B ∩ rotateAbout 0 α '' B) := by
  have hη : η ≤ 1 / 4 := by linarith
  have hcA_norm : ‖centroid A‖ ≤ 21000 * η :=
    centroid_norm_of_close hη0 hη hKA hCA hKB hCB hB_in hB_out hcentB hcl
  have hcA_le : ‖centroid A‖ ≤ 1 / 4 := by linarith
  have hA_in : Metric.closedBall (0 : ℂ) (3 / 4) ⊆ A := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have h1 : (1 - η)⁻¹ • z ∈ B := hB_in <| by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      rw [inv_mul_le_iff₀ (by linarith)]; linarith
    have := hcl.1 _ h1
    rwa [smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at this
  have hA_out : A ⊆ Metric.closedBall (0 : ℂ) 16 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hB_out (hcl.2 z hz)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by linarith)] at h1
    nlinarith
  let A' := rotateAbout (centroid A) θ '' A
  let B' := rotateAbout 0 α '' B
  have hA'_in : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ A' := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    refine ⟨rotateAbout (centroid A) (-θ) z, hA_in ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hd := (rotateAbout_isometry (centroid A) (-θ)).dist_eq z (centroid A)
      rw [rotateAbout_self, dist_eq_norm, dist_eq_norm] at hd
      calc ‖rotateAbout (centroid A) (-θ) z‖
          ≤ ‖rotateAbout (centroid A) (-θ) z - centroid A‖ + ‖centroid A‖ := norm_le_norm_sub_add _ _
        _ = ‖z - centroid A‖ + ‖centroid A‖ := by rw [hd]
        _ ≤ (‖z‖ + ‖centroid A‖) + ‖centroid A‖ := by linarith [norm_sub_le z (centroid A)]
        _ ≤ 1 / 2 + 2 * ‖centroid A‖ := by linarith
        _ ≤ 3 / 4 := by linarith
    · have h := rotateAbout_neg_rotateAbout (centroid A) (-θ) z
      simpa only [neg_neg] using h
  have hB'_in : Metric.closedBall (0 : ℂ) 1 ⊆ B' := by
    intro z hz
    refine ⟨rotateAbout 0 (-α) z, hB_in ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz ⊢
      have hd := (rotateAbout_isometry 0 (-α)).dist_eq z 0
      rw [rotateAbout_self] at hd
      exact hd.trans_le hz
    · have h := rotateAbout_neg_rotateAbout 0 (-α) z
      simpa only [neg_neg] using h
  let E : ℝ := 42000 * η + 16 * δ
  have hE0 : 0 ≤ E := by dsimp [E]; linarith
  have h2E_lt : 2 * E ≤ 1 / 2 := by dsimp [E]; linarith
  have hη'_eq : η + 2 * E ≤ 100000 * (η + δ) := by dsimp [E]; linarith
  -- Prove Close (η + 2 * E) A' B'
  have hcl' : Close (η + 2 * E) A' B' := by
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      have hzn : ‖z‖ ≤ 12 := by simpa [Metric.mem_closedBall, dist_zero_right] using hB_out hz
      let u : ℂ := rotateAbout (centroid A) θ ((1 - η) • z)
      have hu_mem : u ∈ A' := ⟨(1 - η) • z, hcl.1 z hz, rfl⟩
      let w : ℂ := rotateAbout 0 α z
      have hdiff : ‖(1 - η) • w - u‖ ≤ E := by
        have hEq : (1 - η) • w - u =
            (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • z) +
            (Complex.exp ((θ : ℂ) * Complex.I) - 1) * centroid A := by
          simp only [w, u, rotateAbout, Complex.real_smul]; ring
        rw [hEq]
        calc ‖(Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • z) +
              (Complex.exp ((θ : ℂ) * Complex.I) - 1) * centroid A‖
            ≤ ‖(Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • z)‖ +
              ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) * centroid A‖ := norm_add_le _ _
          _ = ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)‖ * ‖(1 - η) • z‖ +
              ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ * ‖centroid A‖ := by rw [norm_mul, norm_mul]
          _ ≤ |α - θ| * ((1 - η) * ‖z‖) + 2 * ‖centroid A‖ := by
              have h1 := norm_exp_I_sub_le α θ
              have h2 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
                calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
                    ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                  _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
              have h3 : ‖(1 - η) • z‖ = (1 - η) * ‖z‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              rw [h3]
              exact add_le_add
                (mul_le_mul_of_nonneg_right h1 (mul_nonneg (show 0 ≤ 1 - η by linarith) (norm_nonneg z)))
                (mul_le_mul_of_nonneg_right h2 (norm_nonneg (centroid A)))
          _ ≤ δ * 12 + 2 * (21000 * η) := by
              have h6 : |α - θ| ≤ δ := by rwa [abs_sub_comm]
              have h7 : (1 - η) * ‖z‖ ≤ 12 := by nlinarith [norm_nonneg z]
              have h8 : |α - θ| * ((1 - η) * ‖z‖) ≤ δ * 12 :=
                mul_le_mul h6 h7 (by nlinarith [norm_nonneg z]) hδ0
              linarith
          _ ≤ E := by dsimp [E]; linarith
      have hA'_conv : Convex ℝ A' := rotateAbout_convex _ _ hCA
      have h0A' : (0 : ℂ) ∈ A' := hA'_in (Metric.mem_closedBall_self (by norm_num))
      by_cases hE_zero : E = 0
      · have hEq0 : (1 - η) • w = u := sub_eq_zero.mp (norm_le_zero_iff.mp (hE_zero ▸ hdiff))
        have hEq1 : (1 - (η + 2 * E)) • w = u := by rw [hE_zero]; simpa using hEq0
        change (1 - (η + 2 * E)) • w ∈ A'
        rwa [hEq1]
      · have hE_pos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE_zero)
        let s : ℝ := 1 - 2 * E
        let v : ℂ := ((1 - 2 * E) / (2 * E)) • ((1 - η) • w - u)
        have hv_mem : v ∈ A' := hA'_in <| by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
          have h1 : (1 - 2 * E) / (2 * E) * ‖(1 - η) • w - u‖ ≤ (1 - 2 * E) / (2 * E) * E :=
            mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith) (by linarith))
          have h2 : (1 - 2 * E) / (2 * E) * E = (1 - 2 * E) / 2 := by
            field_simp [ne_of_gt hE_pos]
          linarith
        have hcomb := hA'_conv hu_mem hv_mem (a := s) (b := 2 * E) (by linarith) (by linarith) (by dsimp [s]; ring)
        have hcomb_eq : s • u + (2 * E) • v = (s * (1 - η)) • w := by
          dsimp [s, v]
          have hcancel : (2 * E) * ((1 - 2 * E) / (2 * E)) = 1 - 2 * E := by
            rw [mul_comm, div_mul_cancel₀ _ (by linarith)]
          rw [← mul_assoc, ← Complex.ofReal_mul, hcancel]
          push_cast
          ring
        rw [hcomb_eq] at hcomb
        have hle_scale : 1 - (η + 2 * E) ≤ s * (1 - η) := by dsimp [s]; nlinarith
        have hpos_scale : 0 < s * (1 - η) := by dsimp [s]; nlinarith
        let r_t : ℝ := (1 - (η + 2 * E)) / (s * (1 - η))
        have hrt0 : 0 ≤ r_t := div_nonneg (by linarith) (le_of_lt hpos_scale)
        have hrt1 : r_t ≤ 1 := (div_le_one hpos_scale).mpr hle_scale
        have hfinal := hA'_conv h0A' hcomb (a := 1 - r_t) (b := r_t) (sub_nonneg.mpr hrt1) hrt0 (by ring)
        rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hpos_scale)] at hfinal
        exact hfinal
    · rintro _ ⟨z, hz, rfl⟩
      have hzn : ‖z‖ ≤ 16 := by simpa [Metric.mem_closedBall, dist_zero_right] using hA_out hz
      let u : ℂ := rotateAbout 0 α ((1 - η) • z)
      have hu_mem : u ∈ B' := ⟨(1 - η) • z, hcl.2 z hz, rfl⟩
      let w : ℂ := rotateAbout (centroid A) θ z
      have hdiff : ‖(1 - η) • w - u‖ ≤ E := by
        have hEq : (1 - η) • w - u =
            (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) * ((1 - η) • z) +
            (1 - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • centroid A) := by
          simp only [w, u, rotateAbout, Complex.real_smul]; ring
        rw [hEq]
        calc ‖(Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) * ((1 - η) • z) +
              (1 - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • centroid A)‖
            ≤ ‖(Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)) * ((1 - η) • z)‖ +
              ‖(1 - Complex.exp ((θ : ℂ) * Complex.I)) * ((1 - η) • centroid A)‖ := norm_add_le _ _
          _ = ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)‖ * ‖(1 - η) • z‖ +
              ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ * ‖(1 - η) • centroid A‖ := by rw [norm_mul, norm_mul]
          _ ≤ |θ - α| * ((1 - η) * ‖z‖) + 2 * ((1 - η) * ‖centroid A‖) := by
              have h1 := norm_exp_I_sub_le θ α
              have h2 : ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 2 := by
                calc ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖
                    ≤ ‖(1 : ℂ)‖ + ‖Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_sub_le _ _
                  _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
              have h3 : ‖(1 - η) • z‖ = (1 - η) * ‖z‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              have h4 : ‖(1 - η) • centroid A‖ = (1 - η) * ‖centroid A‖ := by
                rw [norm_smul, Real.norm_of_nonneg (by linarith)]
              rw [h3, h4]
              exact add_le_add
                (mul_le_mul_of_nonneg_right h1 (mul_nonneg (by linarith) (norm_nonneg z)))
                (mul_le_mul_of_nonneg_right h2 (mul_nonneg (by linarith) (norm_nonneg (centroid A))))
          _ ≤ δ * 16 + 2 * (21000 * η) := by
              have h7 : (1 - η) * ‖z‖ ≤ 16 := by nlinarith [norm_nonneg z]
              have h8 : |θ - α| * ((1 - η) * ‖z‖) ≤ δ * 16 :=
                mul_le_mul hθα h7 (by nlinarith [norm_nonneg z]) hδ0
              have h9 : (1 - η) * ‖centroid A‖ ≤ 21000 * η := by nlinarith [norm_nonneg (centroid A)]
              linarith
          _ = E := by dsimp [E]; ring
      have hB'_conv : Convex ℝ B' := rotateAbout_convex _ _ hCB
      have h0B' : (0 : ℂ) ∈ B' := hB'_in (Metric.mem_closedBall_self (by norm_num))
      by_cases hE_zero : E = 0
      · have hEq0 : (1 - η) • w = u := sub_eq_zero.mp (norm_le_zero_iff.mp (hE_zero ▸ hdiff))
        have hEq1 : (1 - (η + 2 * E)) • w = u := by rw [hE_zero]; simpa using hEq0
        change (1 - (η + 2 * E)) • w ∈ B'
        rwa [hEq1]
      · have hE_pos : 0 < E := lt_of_le_of_ne hE0 (Ne.symm hE_zero)
        let s : ℝ := 1 - 2 * E
        let v : ℂ := ((1 - 2 * E) / (2 * E)) • ((1 - η) • w - u)
        have hv_mem : v ∈ B' := hB'_in <| by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
          have h1 : (1 - 2 * E) / (2 * E) * ‖(1 - η) • w - u‖ ≤ (1 - 2 * E) / (2 * E) * E :=
            mul_le_mul_of_nonneg_left hdiff (div_nonneg (by linarith) (by linarith))
          have h2 : (1 - 2 * E) / (2 * E) * E = (1 - 2 * E) / 2 := by
            field_simp [ne_of_gt hE_pos]
          linarith
        have hcomb := hB'_conv hu_mem hv_mem (a := s) (b := 2 * E) (by linarith) (by linarith) (by dsimp [s]; ring)
        have hcomb_eq : s • u + (2 * E) • v = (s * (1 - η)) • w := by
          dsimp [s, v]
          have hcancel : (2 * E) * ((1 - 2 * E) / (2 * E)) = 1 - 2 * E := by
            rw [mul_comm, div_mul_cancel₀ _ (by linarith)]
          rw [← mul_assoc, ← Complex.ofReal_mul, hcancel]
          push_cast
          ring
        rw [hcomb_eq] at hcomb
        have hle_scale : 1 - (η + 2 * E) ≤ s * (1 - η) := by dsimp [s]; nlinarith
        have hpos_scale : 0 < s * (1 - η) := by dsimp [s]; nlinarith
        let r_t : ℝ := (1 - (η + 2 * E)) / (s * (1 - η))
        have hrt0 : 0 ≤ r_t := div_nonneg (by linarith) (le_of_lt hpos_scale)
        have hrt1 : r_t ≤ 1 := (div_le_one hpos_scale).mpr hle_scale
        have hfinal := hB'_conv h0B' hcomb (a := 1 - r_t) (b := r_t) (sub_nonneg.mpr hrt1) hrt0 (by ring)
        rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hpos_scale)] at hfinal
        exact hfinal
  have hcl_inter := close_inter (by linarith) (by linarith) hCA (rotateAbout_convex _ _ hCA)
    hCB (rotateAbout_convex _ _ hCB) (hA_in (Metric.mem_closedBall_self (by norm_num)))
    (hA'_in (Metric.mem_closedBall_self (by norm_num)))
    (hB_in (Metric.mem_closedBall_self (by norm_num)))
    (hB'_in (Metric.mem_closedBall_self (by norm_num))) hcl hcl'
  have hmax_le : max η (η + 2 * E) ≤ 100000 * (η + δ) := max_le (by linarith) hη'_eq
  exact close_mono hmax_le (by linarith) (hCA.inter (rotateAbout_convex _ _ hCA))
    (hCB.inter (rotateAbout_convex _ _ hCB))
    ⟨hA_in (Metric.mem_closedBall_self (by norm_num)), hA'_in (Metric.mem_closedBall_self (by norm_num))⟩
    ⟨hB_in (Metric.mem_closedBall_self (by norm_num)), hB'_in (Metric.mem_closedBall_self (by norm_num))⟩
    hcl_inter

-- Ideal dyadic symmetrization sequence starting from K₀
private noncomputable def idealSeq (K₀ : Set ℂ) : ℕ → Set ℂ
  | 0 => K₀
  | j + 1 => idealSeq K₀ j ∩ rotateAbout 0 (Real.pi / (2 : ℝ) ^ j) '' idealSeq K₀ j

private lemma idealSeq_props {K₀ : Set ℂ} (hK : IsCompact K₀) (hC : Convex ℝ K₀)
    (hcent : centroid K₀ = 0) (hIn : Metric.closedBall (0 : ℂ) 1 ⊆ K₀)
    (hOut : K₀ ⊆ Metric.closedBall (0 : ℂ) 12) (j : ℕ) :
    IsCompact (idealSeq K₀ j) ∧ Convex ℝ (idealSeq K₀ j) ∧
      Metric.closedBall (0 : ℂ) 1 ⊆ idealSeq K₀ j ∧
      idealSeq K₀ j ⊆ Metric.closedBall (0 : ℂ) 12 ∧
      centroid (idealSeq K₀ j) = 0 ∧
      (1 ≤ j → ∀ z ∈ idealSeq K₀ j, rotateAbout 0 (2 * Real.pi / (2 : ℝ) ^ j) z ∈ idealSeq K₀ j) := by
  induction j with
  | zero =>
    exact ⟨hK, hC, hIn, hOut, hcent, fun h => by omega⟩
  | succ j ih =>
    obtain ⟨hKj, hCj, hInj, hOutj, _, hinvj⟩ := ih
    let α : ℝ := Real.pi / (2 : ℝ) ^ j
    have hK' : IsCompact (idealSeq K₀ (j + 1)) :=
      hKj.inter_right (rotateAbout_compact 0 α hKj).isClosed
    have hC' : Convex ℝ (idealSeq K₀ (j + 1)) :=
      hCj.inter (rotateAbout_convex 0 α hCj)
    have hIn' : Metric.closedBall (0 : ℂ) 1 ⊆ idealSeq K₀ (j + 1) := by
      intro z hz
      refine ⟨hInj hz, rotateAbout 0 (-α) z, hInj ?_, ?_⟩
      · rw [Metric.mem_closedBall] at hz ⊢
        have hd := (rotateAbout_isometry 0 (-α)).dist_eq z 0
        rw [rotateAbout_self] at hd
        exact hd.trans_le hz
      · have h := rotateAbout_neg_rotateAbout 0 (-α) z
        simpa only [neg_neg] using h
    have hOut' : idealSeq K₀ (j + 1) ⊆ Metric.closedBall (0 : ℂ) 12 :=
      Set.inter_subset_left.trans hOutj
    have hinv' : ∀ z ∈ idealSeq K₀ (j + 1),
        rotateAbout 0 (2 * Real.pi / (2 : ℝ) ^ (j + 1)) z ∈ idealSeq K₀ (j + 1) := by
      have hα_eq : 2 * Real.pi / (2 : ℝ) ^ (j + 1) = α := by
        dsimp [α]; rw [pow_succ]; ring
      rw [hα_eq]
      intro z hz
      refine ⟨?_, z, hz.1, rfl⟩
      obtain ⟨w, hw, hwz⟩ := hz.2
      rw [← hwz, rotateAbout_add]
      have h2α : α + α = 2 * Real.pi / (2 : ℝ) ^ j := by dsimp [α]; ring
      rw [h2α]
      by_cases hj0 : j = 0
      · subst hj0
        simp only [pow_zero, div_one, rotateAbout, zero_add, sub_zero,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, one_mul]
        exact hw
      · exact hinvj (Nat.one_le_iff_ne_zero.mpr hj0) w hw
    -- Symmetry under -1 implies centroid = 0
    have hneg_inv : ∀ z ∈ idealSeq K₀ (j + 1), (-1 : ℂ) * z ∈ idealSeq K₀ (j + 1) := by
      have hiter : ∀ (n : ℕ) (z : ℂ), z ∈ idealSeq K₀ (j + 1) →
          rotateAbout 0 ((n : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (j + 1))) z ∈ idealSeq K₀ (j + 1) := by
        intro n
        induction n with
        | zero => intro z hz; simpa [rotateAbout] using hz
        | succ n ihn =>
          intro z hz
          have h1 : rotateAbout 0 (((n + 1 : ℕ) : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (j + 1))) z =
              rotateAbout 0 (2 * Real.pi / (2 : ℝ) ^ (j + 1))
                (rotateAbout 0 ((n : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (j + 1))) z) := by
            rw [rotateAbout_add]; congr 1; push_cast; ring
          rw [h1]; exact hinv' _ (ihn z hz)
      intro z hz
      have hpi := hiter (2 ^ j) z hz
      have hpi_eq : ((2 ^ j : ℕ) : ℝ) * (2 * Real.pi / (2 : ℝ) ^ (j + 1)) = Real.pi := by
        push_cast; rw [pow_succ]; field_simp [show (2 : ℝ) ^ j ≠ 0 by positivity]
      rw [hpi_eq] at hpi
      simpa [rotateAbout, Complex.exp_pi_mul_I] using hpi
    have hcent' : centroid (idealSeq K₀ (j + 1)) = 0 := by
      have hEq : (fun z : ℂ => (-1 : ℂ) * z) '' idealSeq K₀ (j + 1) = idealSeq K₀ (j + 1) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact hneg_inv w hw
        · intro hz; refine ⟨(-1 : ℂ) * z, hneg_inv z hz, by ring⟩
      have hc := centroid_mul_unit (-1 : ℂ) (by simp) hK'.isClosed.measurableSet
      rw [hEq] at hc
      have h2 : centroid (idealSeq K₀ (j + 1)) = -centroid (idealSeq K₀ (j + 1)) := by
        simpa using hc
      have h3 : (2 : ℂ) * centroid (idealSeq K₀ (j + 1)) = 0 := by linear_combination h2
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    exact ⟨hK', hC', hIn', hOut', hcent', fun _ => hinv'⟩

-- Main theorem H3
theorem main : OMA.R_mo_265431_R1.H3 := by
  rintro ⟨ε, p, hε_pos, hp_pos, hp⟩
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε_pos one_pos
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  -- Pick m ≥ 2 with cos(π / 2^m) ≥ 1 - ε' / 10
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (100 / ε')
  let m : ℕ := max 2 m₀
  have hm_ge2 : 2 ≤ m := le_max_left _ _
  have hcos_ge : 1 - ε' / 10 ≤ Real.cos (Real.pi / (2 : ℝ) ^ m) := by
    have h1 : 1 - (Real.pi / (2 : ℝ) ^ m) ^ 2 / 2 ≤ Real.cos (Real.pi / (2 : ℝ) ^ m) :=
      Real.one_sub_sq_div_two_le_cos
    have h2m_ge : (100 / ε') ≤ (2 : ℝ) ^ m := by
      have hm_gt : (100 / ε') < (m : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_right 2 m₀)
      have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
      linarith
    have hpi_le : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    have hsq_le : (Real.pi / (2 : ℝ) ^ m) ^ 2 / 2 ≤ ε' / 10 := by
      have hdiv : Real.pi / (2 : ℝ) ^ m ≤ 4 / (100 / ε') := by
        calc Real.pi / (2 : ℝ) ^ m ≤ 4 / (2 : ℝ) ^ m := by gcongr
          _ ≤ 4 / (100 / ε') := by gcongr
      have hdiv' : 4 / (100 / ε') = ε' / 25 := by field_simp [ne_of_gt hε'_pos]; ring
      rw [hdiv'] at hdiv
      have hsq : (Real.pi / (2 : ℝ) ^ m) ^ 2 ≤ (ε' / 25) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv 2
      nlinarith
    linarith
  -- Choose δ > 0 so perturbed angles stay in (0, 2π) and η_m ≤ ε' / 1000000
  let δ : ℝ := min (Real.pi / (4 : ℝ) ^ (m + 1)) (ε' / (1000000 * (100001 : ℝ) ^ m))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  -- Box of (m + 1) angles: θ₀ ∈ [π/3, 2π/3], θ_{j+1} ∈ [π/2^j - δ, π/2^j + δ]
  let box_i : Fin (m + 1) → Set ℝ := fun i =>
    if h : i.1 = 0 then Set.Icc (Real.pi / 3) (2 * Real.pi / 3)
    else Set.Icc (Real.pi / (2 : ℝ) ^ (i.1 - 1) - δ) (Real.pi / (2 : ℝ) ^ (i.1 - 1) + δ)
  let S_box : Set (Fin (m + 1) → ℝ) := Set.univ.pi box_i
  have hbox_meas : ∀ i : Fin (m + 1), MeasurableSet (box_i i) := by
    intro i; dsimp [box_i]; split_ifs <;> exact measurableSet_Icc
  have hS_box_meas : MeasurableSet S_box :=
    MeasurableSet.univ_pi hbox_meas
  let ν₁ : Measure (Fin (m + 1) → ℝ) := Measure.pi (fun _ : Fin (m + 1) => angleLaw)
  have hq_pos : 0 < ν₁ S_box := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    refine ne_of_gt ?_
    dsimp [box_i]
    split_ifs with h0
    · have hsub : Set.Icc (Real.pi / 3) (2 * Real.pi / 3) ⊆ Set.Ico 0 (2 * Real.pi) :=
        fun x hx => ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      rw [angleLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr hsub, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (by positivity)) (by linarith [Real.pi_pos]))
    · have hj_lt : i.1 - 1 < m := by omega
      have hδ_lt_α : δ < Real.pi / (2 : ℝ) ^ (i.1 - 1) := by
        calc δ ≤ Real.pi / (4 : ℝ) ^ (m + 1) := min_le_left _ _
          _ < Real.pi / (2 : ℝ) ^ (i.1 - 1) := by
              apply div_lt_div_of_pos_left Real.pi_pos (by positivity)
              calc (2 : ℝ) ^ (i.1 - 1) ≤ (2 : ℝ) ^ m :=
                    pow_le_pow_right₀ (by norm_num) (le_of_lt hj_lt)
                _ < (4 : ℝ) ^ (m + 1) := by
                    have : (4 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
                      rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
                    rw [this]; nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)]
      have hα_le_pi : Real.pi / (2 : ℝ) ^ (i.1 - 1) ≤ Real.pi :=
        div_le_self (le_of_lt Real.pi_pos) (one_le_pow₀ (by norm_num))
      have hsub : Set.Icc (Real.pi / (2 : ℝ) ^ (i.1 - 1) - δ) (Real.pi / (2 : ℝ) ^ (i.1 - 1) + δ) ⊆
          Set.Ico 0 (2 * Real.pi) := fun x hx =>
        ⟨by linarith [hx.1, hδ_lt_α], by linarith [hx.2, hα_le_pi, hδ_lt_α]⟩
      rw [angleLaw, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr hsub, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr (by positivity)) (by linarith))
  refine ⟨ν₁ S_box * p, ENNReal.mul_pos (ne_of_gt hq_pos) (ne_of_gt hp_pos), ?_⟩
  intro R hK hC hI
  -- Translate R so centroid = 0 without changing survival probability
  have hR_vol_pos : 0 < volume R :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hI) (measure_mono interior_subset)
  let R₀ : Set ℂ := simMap 1 (-centroid R) '' R
  have hR₀_eq : {θ : ℕ → ℝ | 0 < volume (⋂ n : ℕ, region R₀ θ n)} =
      {θ : ℕ → ℝ | 0 < volume (⋂ n : ℕ, region R θ n)} :=
    posArea_simMap one_pos (-centroid R) hK hC hI
  rw [← hR₀_eq]
  have hR₀_K : IsCompact R₀ := hK.image (by unfold simMap; fun_prop)
  have hR₀_C : Convex ℝ R₀ := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x₀, hx₀, rfl⟩ := hx; obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨a • x₀ + b • y₀, hC hx₀ hy₀ ha hb hab, ?_⟩
    simp only [simMap, one_smul, Complex.real_smul]
    have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    linear_combination (-centroid R) * h1.symm
  have hR₀_I : (interior R₀).Nonempty := by
    obtain ⟨x, hx⟩ := hI
    have hEq : R₀ = (Homeomorph.addRight (-centroid R)) '' R := by
      ext z; simp only [R₀, Set.mem_image, simMap, one_smul]; rfl
    rw [hEq, ← (Homeomorph.addRight (-centroid R)).image_interior]
    exact ⟨x + (-centroid R), x, hx, rfl⟩
  have hR₀_cent : centroid R₀ = 0 := by
    have hEq : R₀ = (fun z => z + (-centroid R)) '' R := by
      ext z; simp only [R₀, Set.mem_image, simMap, one_smul]
    rw [hEq, centroid_add_right (-centroid R) hK.isClosed.measurableSet hR_vol_pos
      hK.measure_lt_top (continuous_id.continuousOn.integrableOn_compact hK)]
    abel
  -- Split angleStream at m + 1
  let E : Set (ℕ → ℝ) := {θ | 0 < volume (⋂ n : ℕ, region R₀ θ n)}
  have hE : MeasurableSet E := measurableSet_pos_vol hR₀_K hR₀_C hR₀_I
  have hmap := angleStream_eq_map_split (m + 1)
  have hE_eq : angleStream E = (ν₁.prod angleStream) ((splitEquiv (m + 1)).symm ⁻¹' E) := by
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply (splitEquiv (m + 1)).symm.measurable hE]
  rw [hE_eq, Measure.prod_apply ((splitEquiv (m + 1)).symm.measurable hE)]
  have hslice_ge : ∀ x : Fin (m + 1) → ℝ,
      S_box.indicator (fun _ => p) x ≤
        angleStream (Prod.mk x ⁻¹' ((splitEquiv (m + 1)).symm ⁻¹' E)) := by
    intro x
    by_cases hx : x ∈ S_box
    · rw [Set.indicator_of_mem hx]
      let θ₀ : ℕ → ℝ := (splitEquiv (m + 1)).symm (x, fun _ => 0)
      let S_end : Set ℂ := region R₀ θ₀ (m + 1)
      have hslice_eq : Prod.mk x ⁻¹' ((splitEquiv (m + 1)).symm ⁻¹' E) =
          {y : ℕ → ℝ | 0 < volume (⋂ k : ℕ, region S_end y k)} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]
        have hreg : region R₀ ((splitEquiv (m + 1)).symm (x, y)) (m + 1) = S_end := by
          apply region_depends_prefix
          intro i hi
          change (if h : i < m + 1 then x ⟨i, h⟩ else y (i - (m + 1))) =
            (if h : i < m + 1 then x ⟨i, h⟩ else (0 : ℝ))
          simp [hi]
        have htail : (fun j : ℕ => (splitEquiv (m + 1)).symm (x, y) (m + 1 + j)) = y := by
          ext j
          change (if h : m + 1 + j < m + 1 then x ⟨m + 1 + j, h⟩ else y (m + 1 + j - (m + 1))) = y j
          rw [dif_neg (by omega), Nat.add_sub_cancel_left]
        rw [iInter_region_shift hR₀_K hR₀_C hR₀_I ((splitEquiv (m + 1)).symm (x, y)) (m + 1), hreg, htail]
      rw [hslice_eq]
      -- Step 1: 1-step rounding at coordinate 0
      have hx0 : x ⟨0, Nat.zero_lt_succ m⟩ ∈ Set.Icc (Real.pi / 3) (2 * Real.pi / 3) := by
        have := hx ⟨0, Nat.zero_lt_succ m⟩ (Set.mem_univ _)
        simpa [box_i] using this
      have hθ0_eq : θ₀ 0 = x ⟨0, Nat.zero_lt_succ m⟩ := by
        change (if h : 0 < m + 1 then x ⟨0, h⟩ else (0 : ℝ)) = x ⟨0, Nat.zero_lt_succ m⟩
        rw [dif_pos (Nat.zero_lt_succ m)]
      have hS1_eq : region R₀ θ₀ 1 = R₀ ∩ rotateAbout 0 (θ₀ 0) '' R₀ := by
        rw [region_succ_eq hR₀_K hR₀_C hR₀_I θ₀ 0, show region R₀ θ₀ 0 = R₀ from rfl, hR₀_cent]
      obtain ⟨r₁, hr₁_pos, hK₁_in, hK₁_out, hK₁_cent⟩ :=
        one_step_rounding hR₀_K hR₀_C hR₀_I hR₀_cent (hθ0_eq ▸ hx0)
      let S₁ := region R₀ θ₀ 1
      obtain ⟨hS₁_K, hS₁_C, hS₁_I⟩ := region_invariants hR₀_K hR₀_C hR₀_I θ₀ 1
      let K₁ : Set ℂ := simMap r₁ (-centroid S₁) '' S₁
      have hK₁_in' : Metric.closedBall (0 : ℂ) 1 ⊆ K₁ := by rwa [← hS1_eq] at hK₁_in
      have hK₁_out' : K₁ ⊆ Metric.closedBall (0 : ℂ) 12 := by rwa [← hS1_eq] at hK₁_out
      have hK₁_cent' : centroid K₁ = 0 := by rwa [← hS1_eq] at hK₁_cent
      have hK₁_K : IsCompact K₁ := hS₁_K.image (by unfold simMap; fun_prop)
      have hK₁_C : Convex ℝ K₁ := by
        intro a ha b hb s t hs ht hst
        obtain ⟨a₀, ha₀, rfl⟩ := ha; obtain ⟨b₀, hb₀, rfl⟩ := hb
        refine ⟨s • a₀ + t • b₀, hS₁_C ha₀ hb₀ hs ht hst, ?_⟩
        simp only [simMap, Complex.real_smul]
        have h1 : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
        linear_combination (r₁ : ℂ) * (-centroid S₁) * h1.symm
      have hK₁_I : (interior K₁).Nonempty :=
        ⟨0, interior_mono hK₁_in' (Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos))⟩
      -- Track P_j := region K₁ (fun j => θ₀ (j + 1)) j vs idealSeq K₁ j for j = 0..m
      let φ : ℕ → ℝ := fun j => θ₀ (j + 1)
      have hP_m_eq : region K₁ φ m = simMap r₁ (-centroid S₁) '' S_end := by
        rw [simMap_region hr₁_pos (-centroid S₁) hS₁_K hS₁_C hS₁_I φ m]
        congr 1
        have hadd := region_add R₀ θ₀ 1 m
        rw [show 1 + m = m + 1 by omega] at hadd
        have hshift : (fun j => θ₀ (1 + j)) = φ := by ext j; dsimp [φ]; congr 1; omega
        rw [hshift] at hadd
        exact hadd.symm
      -- Inductive closeness bound for j ≤ m
      have hclose_ind : ∀ j : ℕ, j ≤ m →
          Close (((100001 : ℝ) ^ j - 1) * δ) (region K₁ φ j) (idealSeq K₁ j) := by
        intro j
        induction j with
        | zero =>
          intro _; simp [Close, region, idealSeq]
        | succ j ih =>
          intro hjm
          have hcl_j := ih (Nat.le_of_succ_le hjm)
          obtain ⟨hPj_K, hPj_C, _⟩ := region_invariants hK₁_K hK₁_C hK₁_I φ j
          obtain ⟨hIj_K, hIj_C, hIj_in, hIj_out, hIj_cent, _⟩ :=
            idealSeq_props hK₁_K hK₁_C hK₁_cent' hK₁_in' hK₁_out' j
          have hη_nonneg : 0 ≤ ((100001 : ℝ) ^ j - 1) * δ :=
            mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (le_of_lt hδ_pos)
          have hsmall : 100000 * (((100001 : ℝ) ^ j - 1) * δ + δ) ≤ 1 / 4 := by
            have h1 : 100000 * (((100001 : ℝ) ^ j - 1) * δ + δ) =
                100000 * (100001 : ℝ) ^ j * δ := by ring
            rw [h1]
            have hpow : (100001 : ℝ) ^ j ≤ (100001 : ℝ) ^ m :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hjm)
            have hδ_le : δ ≤ ε' / (1000000 * (100001 : ℝ) ^ m) := min_le_right _ _
            have hprod : 100000 * (100001 : ℝ) ^ j * δ ≤ 100000 * (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) := by
              gcongr
            have hsimp : 100000 * (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) = ε' / 10 := by
              field_simp [show (100001 : ℝ) ^ m ≠ 0 by positivity]; ring
            linarith
          have hφj_close : |φ j - Real.pi / (2 : ℝ) ^ j| ≤ δ := by
            have hlt : j + 1 < m + 1 := Nat.succ_lt_succ (Nat.lt_of_succ_le hjm)
            have hmem := hx ⟨j + 1, hlt⟩ (Set.mem_univ _)
            have hne0 : (⟨j + 1, hlt⟩ : Fin (m + 1)).1 ≠ 0 := Nat.succ_ne_zero j
            have hφeq : φ j = x ⟨j + 1, hlt⟩ := by
              change (if h : j + 1 < m + 1 then x ⟨j + 1, h⟩ else (0 : ℝ)) = x ⟨j + 1, hlt⟩
              rw [dif_pos hlt]
            rw [hφeq]
            simp only [box_i, hne0, ↓reduceDIte, Nat.add_sub_cancel] at hmem
            exact abs_sub_le_iff.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
          have hstep := close_rotate_step hη_nonneg (le_of_lt hδ_pos) hsmall
            hPj_K hPj_C hIj_K hIj_C hIj_in hIj_out hIj_cent hcl_j hφj_close
          rw [← region_succ_eq hK₁_K hK₁_C hK₁_I φ j] at hstep
          have hle_next : 100000 * (((100001 : ℝ) ^ j - 1) * δ + δ) ≤ ((100001 : ℝ) ^ (j + 1) - 1) * δ := by
            rw [pow_succ]; nlinarith [show (1 : ℝ) ≤ (100001 : ℝ) ^ j from one_le_pow₀ (by norm_num)]
          obtain ⟨hPj1_K, hPj1_C, _⟩ := region_invariants hK₁_K hK₁_C hK₁_I φ (j + 1)
          obtain ⟨hIj1_K, hIj1_C, hIj1_in, _, _, _⟩ :=
            idealSeq_props hK₁_K hK₁_C hK₁_cent' hK₁_in' hK₁_out' (j + 1)
          have h0Pj1 : (0 : ℂ) ∈ region K₁ φ (j + 1) := by
            have := hstep.1 0 (hIj1_in (Metric.mem_closedBall_self (by norm_num)))
            simpa using this
          have h0Ij1 : (0 : ℂ) ∈ idealSeq K₁ (j + 1) :=
            hIj1_in (Metric.mem_closedBall_self (by norm_num))
          have hbound_next : ((100001 : ℝ) ^ (j + 1) - 1) * δ ≤ 1 := by
            have hδ_le : δ ≤ ε' / (1000000 * (100001 : ℝ) ^ m) := min_le_right _ _
            have hpow : (100001 : ℝ) ^ (j + 1) ≤ (100001 : ℝ) ^ m :=
              pow_le_pow_right₀ (by norm_num) hjm
            have h1 : ((100001 : ℝ) ^ (j + 1) - 1) * δ ≤ (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) := by
              have : (100001 : ℝ) ^ (j + 1) - 1 ≤ (100001 : ℝ) ^ m := by linarith
              calc ((100001 : ℝ) ^ (j + 1) - 1) * δ ≤ (100001 : ℝ) ^ m * δ :=
                    mul_le_mul_of_nonneg_right this (le_of_lt hδ_pos)
                _ ≤ (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) :=
                    mul_le_mul_of_nonneg_left hδ_le (by positivity)
            have h2 : (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) = ε' / 1000000 := by
              field_simp [show (100001 : ℝ) ^ m ≠ 0 by positivity]
            linarith
          exact close_mono hle_next hbound_next hPj1_C hIj1_C h0Pj1 h0Ij1 hstep
      -- At j = m: P_m = region K₁ φ m is ε'-close to a disk!
      let P_m := region K₁ φ m
      let I_m := idealSeq K₁ m
      let η_m : ℝ := ((100001 : ℝ) ^ m - 1) * δ
      have hcl_m : Close η_m P_m I_m := hclose_ind m (le_refl m)
      have hηm_nonneg : 0 ≤ η_m :=
        mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (le_of_lt hδ_pos)
      have hηm_le : η_m ≤ ε' / 1000000 := by
        have hδ_le : δ ≤ ε' / (1000000 * (100001 : ℝ) ^ m) := min_le_right _ _
        have h1 : η_m ≤ (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) := by
          dsimp [η_m]
          calc ((100001 : ℝ) ^ m - 1) * δ ≤ (100001 : ℝ) ^ m * δ :=
                mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
            _ ≤ (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) :=
                mul_le_mul_of_nonneg_left hδ_le (by positivity)
        have h2 : (100001 : ℝ) ^ m * (ε' / (1000000 * (100001 : ℝ) ^ m)) = ε' / 1000000 := by
          field_simp [show (100001 : ℝ) ^ m ≠ 0 by positivity]
        linarith
      obtain ⟨hPm_K, hPm_C, hPm_I⟩ := region_invariants hK₁_K hK₁_C hK₁_I φ m
      obtain ⟨hIm_K, hIm_C, hIm_in, hIm_out, hIm_cent, hIm_inv⟩ :=
        idealSeq_props hK₁_K hK₁_C hK₁_cent' hK₁_in' hK₁_out' m
      have hcPm_norm : ‖centroid P_m‖ ≤ 21000 * η_m :=
        centroid_norm_of_close hηm_nonneg (by linarith) hPm_K hPm_C hIm_K hIm_C hIm_in hIm_out hIm_cent hcl_m
      have hgon := regular_gon_inradius hIm_K hIm_C (hIm_in (Metric.mem_closedBall_self (by norm_num)))
        hm_ge2 (hIm_inv (by omega))
      let R_m : ℝ := sSup (norm '' I_m)
      have hRm_ge1 : 1 ≤ R_m := by
        have hcpt : IsCompact (norm '' I_m) := hIm_K.image continuous_norm
        have h1 : (1 : ℂ) ∈ I_m := hIm_in (by simp [Metric.mem_closedBall])
        simpa using le_csSup hcpt.bddAbove ⟨(1 : ℂ), h1, by simp⟩
      let r_f : ℝ := (1 - η_m) * R_m * Real.cos (Real.pi / (2 : ℝ) ^ m) - ‖centroid P_m‖
      let R_f : ℝ := R_m / (1 - η_m) + ‖centroid P_m‖
      have hrf_pos : 0 < r_f := by
        have h1 : (1 - η_m) * Real.cos (Real.pi / (2 : ℝ) ^ m) ≥ 1 - 0.11 * ε' := by nlinarith
        have h2 : ‖centroid P_m‖ ≤ 0.03 * ε' * R_m := by nlinarith
        dsimp [r_f]; nlinarith
      have hRf_le : R_f ≤ (1 + ε') * r_f := by
        have h1 : R_m / (1 - η_m) ≤ R_m * (1 + 2 * η_m) := by
          rw [div_le_iff₀ (by linarith)]
          have hfac : 1 ≤ (1 + 2 * η_m) * (1 - η_m) := by nlinarith
          have heq : R_m * (1 + 2 * η_m) * (1 - η_m) = R_m * ((1 + 2 * η_m) * (1 - η_m)) := by ring
          rw [heq]; nlinarith
        have h2 : (1 - η_m) * Real.cos (Real.pi / (2 : ℝ) ^ m) ≥ 1 - 0.11 * ε' := by nlinarith
        have h3 : ‖centroid P_m‖ ≤ 0.03 * ε' * R_m := by nlinarith
        have h4 : (1 - η_m) * R_m * Real.cos (Real.pi / (2 : ℝ) ^ m) ≥ (1 - 0.11 * ε') * R_m := by
          have : (1 - η_m) * R_m * Real.cos (Real.pi / (2 : ℝ) ^ m) =
              ((1 - η_m) * Real.cos (Real.pi / (2 : ℝ) ^ m)) * R_m := by ring
          rw [this]; nlinarith
        dsimp [r_f, R_f]
        nlinarith
      have hPm_ball_in : Metric.closedBall (centroid P_m) r_f ⊆ P_m := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm] at hz
        have hzn : ‖z‖ ≤ (1 - η_m) * (R_m * Real.cos (Real.pi / (2 : ℝ) ^ m)) := by
          have := norm_le_norm_sub_add z (centroid P_m)
          dsimp [r_f] at hz; linarith
        have h1 : (1 - η_m)⁻¹ • z ∈ I_m := hgon.1 <| by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
          rw [inv_mul_le_iff₀ (by linarith)]; exact hzn
        have := hcl_m.1 _ h1
        rwa [smul_smul, mul_inv_cancel₀ (by linarith), one_smul] at this
      have hPm_ball_out : P_m ⊆ Metric.closedBall (centroid P_m) R_f := by
        intro z hz
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 : ‖(1 - η_m) • z‖ ≤ R_m := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hgon.2 (hcl_m.2 z hz)
        rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h1
        have hzn : ‖z‖ ≤ R_m / (1 - η_m) := (le_div_iff₀' (by linarith)).mpr h1
        calc ‖z - centroid P_m‖ ≤ ‖z‖ + ‖centroid P_m‖ := norm_sub_le _ _
          _ ≤ R_f := by dsimp [R_f]; linarith
      -- Rescale P_m to K_f with centroid 0 and closedBall 0 1 ⊆ K_f ⊆ closedBall 0 (1 + ε)
      let K_f : Set ℂ := simMap r_f⁻¹ (-centroid P_m) '' P_m
      have hKf_K : IsCompact K_f := hPm_K.image (by unfold simMap; fun_prop)
      have hKf_C : Convex ℝ K_f := by
        intro a ha b hb s t hs ht hst
        obtain ⟨a₀, ha₀, rfl⟩ := ha; obtain ⟨b₀, hb₀, rfl⟩ := hb
        refine ⟨s • a₀ + t • b₀, hPm_C ha₀ hb₀ hs ht hst, ?_⟩
        simp only [simMap, Complex.real_smul, Complex.ofReal_inv]
        have h1 : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
        linear_combination ((r_f : ℂ)⁻¹ * (-centroid P_m)) * h1.symm
      have hKf_in : Metric.closedBall (0 : ℂ) 1 ⊆ K_f := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        refine ⟨centroid P_m + r_f • z, hPm_ball_in ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (le_of_lt hrf_pos)]
          nlinarith
        · dsimp [simMap]
          simp only [Complex.ofReal_inv]
          have hr_ne : (r_f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hrf_pos)
          field_simp [hr_ne]; ring
      have hKf_out : K_f ⊆ Metric.closedBall (0 : ℂ) (1 + ε) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, simMap, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hrf_pos)), ← sub_eq_add_neg]
        have h1 : ‖z - centroid P_m‖ ≤ R_f := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hPm_ball_out hz
        rw [inv_mul_le_iff₀ hrf_pos]
        calc ‖z - centroid P_m‖ ≤ R_f := h1
          _ ≤ (1 + ε') * r_f := hRf_le
          _ ≤ (1 + ε) * r_f := by nlinarith
          _ = r_f * (1 + ε) := mul_comm _ _
      have hPm_vol_pos : 0 < volume P_m :=
        lt_of_lt_of_le (isOpen_interior.measure_pos volume hPm_I) (measure_mono interior_subset)
      have hKf_cent : centroid K_f = 0 := by
        dsimp [K_f]
        rw [simMap_eq_comp,
          centroid_smul_pos (inv_pos.mpr hrf_pos) (hPm_K.image (continuous_add_const _)).isClosed.measurableSet,
          centroid_add_right (-centroid P_m) hPm_K.isClosed.measurableSet hPm_vol_pos
            hPm_K.measure_lt_top (continuous_id.continuousOn.integrableOn_compact hPm_K)]
        dsimp [P_m]
        simp only [add_neg_cancel, mul_zero]
      -- Chain similarity equivalences: S_end → P_m → K_f
      obtain ⟨hSend_K, hSend_C, hSend_I⟩ := region_invariants hR₀_K hR₀_C hR₀_I θ₀ (m + 1)
      have h1_eq : {y : ℕ → ℝ | 0 < volume (⋂ k : ℕ, region P_m y k)} =
          {y : ℕ → ℝ | 0 < volume (⋂ k : ℕ, region S_end y k)} := by
        rw [show P_m = simMap r₁ (-centroid S₁) '' S_end from hP_m_eq]
        exact posArea_simMap hr₁_pos (-centroid S₁) hSend_K hSend_C hSend_I
      have h2_eq : {y : ℕ → ℝ | 0 < volume (⋂ k : ℕ, region K_f y k)} =
          {y : ℕ → ℝ | 0 < volume (⋂ k : ℕ, region P_m y k)} :=
        posArea_simMap (inv_pos.mpr hrf_pos) (-centroid P_m) hPm_K hPm_C hPm_I
      rw [← h1_eq, ← h2_eq]
      exact hp K_f hKf_K hKf_C hKf_in hKf_out hKf_cent
    · rw [Set.indicator_of_notMem hx]; exact bot_le
  calc ν₁ S_box * p = p * ν₁ S_box := mul_comm _ _
    _ = ∫⁻ x, S_box.indicator (fun _ => p) x ∂ν₁ := by
        rw [lintegral_indicator hS_box_meas, setLIntegral_const]
    _ ≤ ∫⁻ x, angleStream (Prod.mk x ⁻¹' ((splitEquiv (m + 1)).symm ⁻¹' E)) ∂ν₁ :=
        lintegral_mono hslice_ge

end OMA.P_mo_265431_R1_H3

theorem OMA.solution : OMA.R_mo_265431_R1.H3 := OMA.P_mo_265431_R1_H3.main

