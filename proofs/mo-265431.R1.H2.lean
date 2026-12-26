import OMAReductions.R_mo_265431_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265431_R1_H2

open OMA.S_mo_265431 MeasureTheory Filter Topology
open scoped ENNReal

private instance : IsProbabilityMeasure angleStream := by
  unfold angleStream
  infer_instance

private lemma rotateAbout_self (c : ℂ) (θ : ℝ) : rotateAbout c θ c = c := by
  simp [rotateAbout]

private lemma rotateAbout_neg_rotateAbout (c : ℂ) (θ : ℝ) (z : ℂ) :
    rotateAbout c (-θ) (rotateAbout c θ z) = z := by
  simp only [rotateAbout, add_sub_cancel_left]
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 := by
    push_cast; ring
  rw [h0, Complex.exp_zero, one_mul, add_sub_cancel]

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
      rw [Measure.restrict_apply measurableSet_closedBall,
        Set.inter_eq_left.mpr hcb_sub_S]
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
    refine ⟨?_, ?_, ?_⟩
    · exact hKn.inter_right (rotateAbout_compact _ _ hKn).isClosed
    · exact hCn.inter (rotateAbout_convex _ _ hCn)
    · have hc : centroid (region R θ n) ∈ interior (region R θ n) :=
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
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [region, ih]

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

-- Continuity of volume and centroid of region R θ n in θ (for fixed R)
private lemma region_continuous_props {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (n : ℕ) :
    (∀ θ₀ : ℕ → ℝ, ∀ z ∈ interior (region R θ₀ n),
      ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Metric.ball z δ ⊆ interior (region R θ n)) ∧
    (∀ θ₀ : ℕ → ℝ, ∀ z, z ∉ region R θ₀ n →
      ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Disjoint (Metric.ball z δ) (region R θ n)) ∧
    Continuous (fun θ : ℕ → ℝ => (volume (region R θ n)).toReal) ∧
    Continuous (fun θ : ℕ → ℝ => centroid (region R θ n)) := by
  -- Helper: given the interior & exterior stability at step k, deduce continuity of volume & centroid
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
        have hae : ∀ᵐ z ∂volume, z ∉ frontier (region R θ₀ k) := by
          rw [ae_iff]; simpa using hfront
        filter_upwards [hae] with z hz
        have hcl : closure (region R θ₀ k) = region R θ₀ k :=
          (region_invariants hK hC hI θ₀ k).1.isClosed.closure_eq
        by_cases hmem : z ∈ region R θ₀ k
        · have hz_int : z ∈ interior (region R θ₀ k) := by
            by_contra hni
            exact hz ⟨by rwa [hcl], hni⟩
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
          Tendsto (fun m => (region R (u m) k).indicator (fun w : ℂ => w) z)
            atTop (𝓝 ((region R θ₀ k).indicator (fun w : ℂ => w) z)) := by
        have hfront : volume (frontier (region R θ₀ k)) = 0 :=
          (region_invariants hK hC hI θ₀ k).2.1.addHaar_frontier (μ := volume)
        have hae : ∀ᵐ z ∂volume, z ∉ frontier (region R θ₀ k) := by
          rw [ae_iff]; simpa using hfront
        filter_upwards [hae] with z hz
        have hcl : closure (region R θ₀ k) = region R θ₀ k :=
          (region_invariants hK hC hI θ₀ k).1.isClosed.closure_eq
        by_cases hmem : z ∈ region R θ₀ k
        · have hz_int : z ∈ interior (region R θ₀ k) := by
            by_contra hni
            exact hz ⟨by rwa [hcl], hni⟩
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
          ∫ z, (region R θ k).indicator id z ∂volume =
            ∫ z in region R θ k, z ∂volume := fun θ =>
        integral_indicator (region_invariants hK hC hI θ k).1.isClosed.measurableSet
      change Tendsto (fun m => ∫ z in region R (u m) k, z ∂volume) atTop
        (𝓝 (∫ z in region R θ₀ k, z ∂volume))
      have hdom' : Tendsto (fun m => ∫ z, (region R (u m) k).indicator id z ∂volume) atTop
          (𝓝 (∫ z, (region R θ₀ k).indicator id z ∂volume)) := hdom
      simpa only [heq_int] using hdom'
    have hcv : Continuous (fun θ : ℕ → ℝ => (volume (region R θ k)).toReal) :=
      hseq_vol.continuous
    have hci : Continuous (fun θ : ℕ → ℝ => ∫ z in region R θ k, z ∂volume) :=
      hseq_int.continuous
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
  -- Main induction on n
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
      refine ⟨δ, hδpos, Eventually.of_forall fun _ => ?_⟩
      exact Set.disjoint_left.mpr fun x hx => hball hx
    exact ⟨hint0, hext0, hcont_of_stab 0 hint0 hext0⟩
  | succ n ih =>
    obtain ⟨hint_n, hext_n, _, hcont_c⟩ := ih
    let g : (ℕ → ℝ) → ℂ → ℂ := fun θ z => rotateAbout (centroid (region R θ n)) (-(θ n)) z
    have hg_cont : ∀ z : ℂ, Continuous (fun θ : ℕ → ℝ => g θ z) := by
      intro z
      dsimp [g, rotateAbout]
      have hθn : Continuous (fun θ : ℕ → ℝ => θ n) := continuous_apply n
      fun_prop
    have hg_mem_iff : ∀ θ z, z ∈ region R θ (n + 1) ↔
        z ∈ region R θ n ∧ g θ z ∈ region R θ n := by
      intro θ z
      rw [region_succ_eq hK hC hI θ n]
      constructor
      · rintro ⟨hz1, w, hw, rfl⟩
        exact ⟨hz1, by simpa [g, rotateAbout_neg_rotateAbout] using hw⟩
      · rintro ⟨hz1, hz2⟩
        refine ⟨hz1, g θ z, hz2, ?_⟩
        dsimp [g]
        have h := rotateAbout_neg_rotateAbout (centroid (region R θ n)) (-(θ n)) z
        simpa only [neg_neg] using h
    have hg_int_iff : ∀ θ z, z ∈ interior (region R θ (n + 1)) ↔
        z ∈ interior (region R θ n) ∧ g θ z ∈ interior (region R θ n) := by
      intro θ z
      rw [region_succ_eq hK hC hI θ n, interior_inter]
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
      intro θ₀ z hz
      rw [hg_int_iff] at hz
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
        calc dist (g θ x) (g θ₀ z)
            ≤ dist (g θ x) (g θ z) + dist (g θ z) (g θ₀ z) := dist_triangle _ _ _
          _ = dist x z + dist (g θ z) (g θ₀ z) := by
              rw [(rotateAbout_isometry _ _).dist_eq]
          _ < δ₂ / 2 + δ₂ / 2 := add_lt_add hx2 h3
          _ = δ₂ := add_halves δ₂
      exact ⟨h1 hx1, h2 hgx⟩
    have hext_succ : ∀ θ₀ : ℕ → ℝ, ∀ z, z ∉ region R θ₀ (n + 1) →
        ∃ δ > 0, ∀ᶠ θ in 𝓝 θ₀, Disjoint (Metric.ball z δ) (region R θ (n + 1)) := by
      intro θ₀ z hz
      rw [hg_mem_iff, not_and_or] at hz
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
          calc dist (g θ x) (g θ₀ z)
              ≤ dist (g θ x) (g θ z) + dist (g θ z) (g θ₀ z) := dist_triangle _ _ _
            _ = dist x z + dist (g θ z) (g θ₀ z) := by
                rw [(rotateAbout_isometry _ _).dist_eq]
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
        (𝓝 (volume (⋂ n : ℕ, region R θ n)).toReal) := by
      refine (ENNReal.tendsto_toReal (ne_of_lt hL_lt)).comp ?_
      exact tendsto_measure_iInter_atTop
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
      have hge : 1 / ((k : ℝ) + 1) ≤ (volume (⋂ n : ℕ, region R θ n)).toReal :=
        ge_of_tendsto htend (Eventually.of_forall hk)
      have htr_pos : 0 < (volume (⋂ n : ℕ, region R θ n)).toReal :=
        lt_of_lt_of_le (by positivity) hge
      by_contra h0
      have heq0 : volume (⋂ n : ℕ, region R θ n) = 0 := le_antisymm (not_lt.mp h0) bot_le
      rw [heq0, ENNReal.toReal_zero] at htr_pos
      exact lt_irrefl 0 htr_pos
  have hset : {θ : ℕ → ℝ | 0 < volume (⋂ n : ℕ, region R θ n)} =
      ⋃ k : ℕ, ⋂ n : ℕ, {θ : ℕ → ℝ | 1 / ((k : ℝ) + 1) ≤ (volume (region R θ n)).toReal} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, hvol_eq]
  rw [hset]
  refine MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => ?_
  exact measurableSet_le measurable_const (hmeas_n n)

-- Split ℕ → ℝ into (Fin m → ℝ) × (ℕ → ℝ)
private def splitEquiv (m : ℕ) : (ℕ → ℝ) ≃ᵐ (Fin m → ℝ) × (ℕ → ℝ) where
  toFun θ := (fun i : Fin m => θ i.1, fun j : ℕ => θ (m + j))
  invFun p n := if h : n < m then p.1 ⟨n, h⟩ else p.2 (n - m)
  left_inv θ := by
    ext n
    by_cases h : n < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; omega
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
        · simp only [hi, ↓reduceIte]
          have := h i.1 hi
          simpa [i.isLt] using this
        · simp [hi]
      · simp only [s₂, Finset.mem_image, Finset.mem_filter] at hj
        obtain ⟨n, ⟨hns, hmn⟩, rfl⟩ := hj
        have hmn' : m + (n - m) = n := Nat.add_sub_of_le hmn
        have h1 := h n hns
        have hlt : ¬ n < m := by omega
        rw [hmn']
        simpa [hlt] using h1
    · rintro ⟨hx, hy⟩ n hns
      change (if h : n < m then x ⟨n, h⟩ else y (n - m)) ∈ t n
      by_cases hlt : n < m
      · rw [dif_pos hlt]
        have h1 := hx ⟨n, hlt⟩
        simpa [hns] using h1
      · rw [dif_neg hlt]
        have hmn : m ≤ n := by omega
        have hj : n - m ∈ s₂ := by
          simp only [s₂, Finset.mem_image, Finset.mem_filter]
          exact ⟨n, ⟨hns, hmn⟩, rfl⟩
        have h2 := hy (n - m) hj
        rwa [Nat.add_sub_of_le hmn] at h2
  rw [hpre, Measure.prod_prod]
  have hν₁ : ν₁ A = ∏ i ∈ s.filter (fun n => n < m), angleLaw (t i) := by
    rw [Measure.pi_pi]
    have hsplit : (∏ i : Fin m, angleLaw (if i.1 ∈ s then t i.1 else Set.univ)) =
        ∏ i ∈ s₁, angleLaw (t i.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.1 ∈ s)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.1 ∈ s),
          angleLaw (if i.1 ∈ s then t i.1 else Set.univ) =
          ∏ i ∈ s₁, angleLaw (t i.1) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [if_pos hi]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.1 ∈ s),
          angleLaw (if i.1 ∈ s then t i.1 else Set.univ) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [if_neg hi]
        exact measure_univ
      rw [h1, h2, mul_one]
    rw [hsplit]
    refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_filter.mpr ⟨hi, i.isLt⟩
    · intro i₁ _ i₂ _ heq; exact Fin.ext heq
    · intro n hn
      simp only [Finset.mem_filter] at hn
      exact ⟨⟨n, hn.2⟩, by simp [s₁, hn.1], rfl⟩
    · intro _ _; rfl
  have hν₂ : ν₂ B = ∏ n ∈ s.filter (fun n => ¬ n < m), angleLaw (t n) := by
    rw [show ν₂ B = ∏ j ∈ s₂, angleLaw (t (m + j)) from
      Measure.infinitePi_pi _ (fun j _ => ht (m + j))]
    refine Finset.prod_bij (fun j _ => m + j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [s₂, Finset.mem_image, Finset.mem_filter] at hj
      obtain ⟨n, ⟨hns, hmn⟩, rfl⟩ := hj
      rw [Nat.add_sub_of_le hmn]
      exact Finset.mem_filter.mpr ⟨hns, by omega⟩
    · intro j₁ _ j₂ _ heq; omega
    · intro n hn
      simp only [Finset.mem_filter] at hn
      have hmn : m ≤ n := by omega
      refine ⟨n - m, ?_, Nat.add_sub_of_le hmn⟩
      simp only [s₂, Finset.mem_image, Finset.mem_filter]
      exact ⟨n, ⟨hn.1, hmn⟩, rfl⟩
    · intro _ _; rfl
  rw [hν₁, hν₂, Finset.prod_filter_mul_prod_filter_not]

private lemma prefix_bound {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) {p : ℝ≥0∞}
    (hp : ∀ K : Set ℂ, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      p ≤ angleStream {θ | 0 < volume (⋂ n : ℕ, region K θ n)})
    (m : ℕ) (S : Set (Fin m → ℝ)) (hS : MeasurableSet S) :
    let E : Set (ℕ → ℝ) := {θ | 0 < volume (⋂ n : ℕ, region R θ n)}
    let C : Set (ℕ → ℝ) := {θ | (fun i : Fin m => θ i.1) ∈ S}
    p * angleStream C ≤ angleStream (E ∩ C) := by
  intro E C
  let ν₁ : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => angleLaw)
  let ν₂ : Measure (ℕ → ℝ) := angleStream
  have hE : MeasurableSet E := measurableSet_pos_vol hK hC hI
  have hC_meas : MeasurableSet C :=
    (measurable_pi_lambda _ fun i : Fin m => measurable_pi_apply i.1) hS
  have hmap := angleStream_eq_map_split m
  have hEC_eq : angleStream (E ∩ C) = (ν₁.prod ν₂) ((splitEquiv m).symm ⁻¹' (E ∩ C)) := by
    rw [← hmap, Measure.map_apply (splitEquiv m).symm.measurable (hE.inter hC_meas)]
  have hC_eq : angleStream C = ν₁ S := by
    rw [← hmap, Measure.map_apply (splitEquiv m).symm.measurable hC_meas]
    have hpreC : (splitEquiv m).symm ⁻¹' C = S ×ˢ (Set.univ : Set (ℕ → ℝ)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, C, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
        splitEquiv]
      have hfun : (fun i : Fin m => if h : (i : ℕ) < m then x ⟨(i : ℕ), h⟩ else y ((i : ℕ) - m)) = x := by
        ext i; simp [i.isLt]
      change ((fun i : Fin m => if h : (i : ℕ) < m then x ⟨(i : ℕ), h⟩ else y ((i : ℕ) - m)) ∈ S) ↔ x ∈ S
      rw [hfun]
    rw [hpreC, Measure.prod_prod, measure_univ, mul_one]
  rw [hEC_eq, hC_eq, Measure.prod_apply ((splitEquiv m).symm.measurable (hE.inter hC_meas))]
  have hle_slice : ∀ x : Fin m → ℝ,
      S.indicator (fun _ => p) x ≤ ν₂ (Prod.mk x ⁻¹' ((splitEquiv m).symm ⁻¹' (E ∩ C))) := by
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      let θ₀ : ℕ → ℝ := (splitEquiv m).symm (x, fun _ => 0)
      let Kx : Set ℂ := region R θ₀ m
      obtain ⟨hKx, hCx, hIx⟩ := region_invariants hK hC hI θ₀ m
      have hslice_eq : Prod.mk x ⁻¹' ((splitEquiv m).symm ⁻¹' (E ∩ C)) =
          {y : ℕ → ℝ | 0 < volume (⋂ k : ℕ, region Kx y k)} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, E, C]
        have hinC : (fun i : Fin m => (splitEquiv m).symm (x, y) i.1) ∈ S := by
          have hfun : (fun i : Fin m => (splitEquiv m).symm (x, y) i.1) = x := by
            ext i; simp [splitEquiv, i.isLt]
          rwa [hfun]
        have hregm : region R ((splitEquiv m).symm (x, y)) m = Kx := by
          apply region_depends_prefix
          intro i hi
          simp [θ₀, splitEquiv, hi]
        have htail : (fun j : ℕ => (splitEquiv m).symm (x, y) (m + j)) = y := by
          ext j; simp [splitEquiv, show ¬(m + j < m) by omega]
        rw [iInter_region_shift hK hC hI ((splitEquiv m).symm (x, y)) m, hregm, htail]
        exact ⟨fun h => h.1, fun h => ⟨h, hinC⟩⟩
      rw [hslice_eq]
      exact hp Kx hKx hCx hIx
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  calc p * ν₁ S
      = ∫⁻ x, S.indicator (fun _ => p) x ∂ν₁ := by
        rw [lintegral_indicator hS, setLIntegral_const]
    _ ≤ ∫⁻ x, ν₂ (Prod.mk x ⁻¹' ((splitEquiv m).symm ⁻¹' (E ∩ C))) ∂ν₁ :=
        lintegral_mono hle_slice

private lemma open_bound {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) {p : ℝ≥0∞}
    (hp : ∀ K : Set ℂ, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      p ≤ angleStream {θ | 0 < volume (⋂ n : ℕ, region K θ n)})
    (U : Set (ℕ → ℝ)) (hU : IsOpen U) :
    let E : Set (ℕ → ℝ) := {θ | 0 < volume (⋂ n : ℕ, region R θ n)}
    p * angleStream U ≤ angleStream (E ∩ U) := by
  intro E
  -- Basic open boxes with rational endpoints indexed by (m : ℕ) and (a b : Fin m → ℚ)
  let box : (Σ m : ℕ, (Fin m → ℚ) × (Fin m → ℚ)) → Set (ℕ → ℝ) := fun ⟨m, a, b⟩ =>
    {θ | ∀ i : Fin m, θ i.1 ∈ Set.Ioo (a i : ℝ) (b i : ℝ)}
  let idx : Type := {q : Σ m : ℕ, (Fin m → ℚ) × (Fin m → ℚ) // box q ⊆ U}
  have : Countable idx := Subtype.countable
  by_cases hne : Nonempty idx
  · obtain ⟨e, he⟩ := exists_surjective_nat idx
    let C : ℕ → Set (ℕ → ℝ) := fun k => ⋃ j ≤ k, box (e j).1
    have hC_mono : Monotone C := by
      intro k₁ k₂ hk
      exact Set.biUnion_subset_biUnion_left (fun j hj => le_trans hj hk)
    have hC_union : (⋃ k : ℕ, C k) = U := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun k => Set.iUnion₂_subset fun j _ => (e j).2
      · intro θ hθ
        rw [isOpen_pi_iff] at hU
        obtain ⟨I, V, hV, hIsub⟩ := hU θ hθ
        let m : ℕ := I.sup id + 1
        have hrat : ∀ i : Fin m, ∃ a b : ℚ, θ i.1 ∈ Set.Ioo (a : ℝ) (b : ℝ) ∧
            (i.1 ∈ I → Set.Ioo (a : ℝ) (b : ℝ) ⊆ V i.1) := by
          intro i
          by_cases hi : i.1 ∈ I
          · obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp (hV i.1 hi).1 (θ i.1) (hV i.1 hi).2
            obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show θ i.1 - ε < θ i.1 by linarith)
            obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show θ i.1 < θ i.1 + ε by linarith)
            refine ⟨a, b, ⟨ha2, hb1⟩, fun _ x hx => hball ?_⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
          · obtain ⟨a, ha⟩ := exists_rat_lt (θ i.1)
            obtain ⟨b, hb⟩ := exists_rat_gt (θ i.1)
            exact ⟨a, b, ⟨ha, hb⟩, fun h => absurd h hi⟩
        choose a b hθab habV using hrat
        let q : Σ m : ℕ, (Fin m → ℚ) × (Fin m → ℚ) := ⟨m, a, b⟩
        have hqsub : box q ⊆ U := by
          intro φ hφ
          apply hIsub
          intro i hi
          have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
          exact habV ⟨i, him⟩ hi (hφ ⟨i, him⟩)
        obtain ⟨j, hj⟩ := he ⟨q, hqsub⟩
        refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨j, le_refl j, ?_⟩⟩
        rw [hj]
        exact hθab
    have hCk_bound : ∀ k : ℕ, p * angleStream (C k) ≤ angleStream (E ∩ C k) := by
      intro k
      let M : ℕ := (Finset.range (k + 1)).sup (fun j => (e j).1.1)
      let S' : Set (Fin M → ℝ) :=
        ⋃ (j : ℕ) (hj : j ≤ k), {x : Fin M → ℝ | ∀ i : Fin (e j).1.1,
          x ⟨i.1, lt_of_lt_of_le i.isLt (Finset.le_sup (f := fun j => (e j).1.1)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩ ∈
            Set.Ioo ((e j).1.2.1 i : ℝ) ((e j).1.2.2 i : ℝ)}
      have hS'_meas : MeasurableSet S' := by
        refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => ?_
        have hset : {x : Fin M → ℝ | ∀ i : Fin (e j).1.1,
            x ⟨i.1, lt_of_lt_of_le i.isLt (Finset.le_sup (f := fun j => (e j).1.1)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩ ∈
              Set.Ioo ((e j).1.2.1 i : ℝ) ((e j).1.2.2 i : ℝ)} =
            ⋂ i : Fin (e j).1.1,
              (fun x : Fin M → ℝ => x ⟨i.1, lt_of_lt_of_le i.isLt
                (Finset.le_sup (f := fun j => (e j).1.1)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩) ⁻¹'
                Set.Ioo ((e j).1.2.1 i : ℝ) ((e j).1.2.2 i : ℝ) := by
          ext x; simp
        rw [hset]
        exact MeasurableSet.iInter fun i => (measurable_pi_apply _) measurableSet_Ioo
      have hCk_eq : C k = {θ : ℕ → ℝ | (fun i : Fin M => θ i.1) ∈ S'} := by
        ext θ
        simp only [C, S', box, Set.mem_iUnion, Set.mem_ofPred_eq]
      rw [hCk_eq]
      exact prefix_bound hK hC hI hp M S' hS'_meas
    have htend1 : Tendsto (fun k => p * angleStream (C k)) atTop (𝓝 (p * angleStream U)) := by
      rw [← hC_union]
      have htp := tendsto_measure_iUnion_atTop (μ := angleStream) hC_mono
      have hp_ne_top : p ≠ ∞ := by
        have h1 : p ≤ angleStream {θ | 0 < volume (⋂ n : ℕ, region R θ n)} := hp R hK hC hI
        exact ne_top_of_le_ne_top (ne_of_lt (lt_of_le_of_lt (prob_le_one) ENNReal.one_lt_top)) h1
      exact (ENNReal.Tendsto.const_mul htp (Or.inr hp_ne_top))
    have htend2 : Tendsto (fun k => angleStream (E ∩ C k)) atTop (𝓝 (angleStream (E ∩ U))) := by
      have hU_inter : (⋃ k : ℕ, E ∩ C k) = E ∩ U := by
        rw [← Set.inter_iUnion, hC_union]
      rw [← hU_inter]
      exact tendsto_measure_iUnion_atTop (μ := angleStream)
        (fun _ _ h => Set.inter_subset_inter_right E (hC_mono h))
    exact le_of_tendsto_of_tendsto htend1 htend2 (Eventually.of_forall hCk_bound)
  · have hUempty : U = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro θ hθ
      rw [isOpen_pi_iff] at hU
      obtain ⟨I, V, hV, hIsub⟩ := hU θ hθ
      let m : ℕ := I.sup id + 1
      have hrat : ∀ i : Fin m, ∃ a b : ℚ, θ i.1 ∈ Set.Ioo (a : ℝ) (b : ℝ) ∧
          (i.1 ∈ I → Set.Ioo (a : ℝ) (b : ℝ) ⊆ V i.1) := by
        intro i
        by_cases hi : i.1 ∈ I
        · obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp (hV i.1 hi).1 (θ i.1) (hV i.1 hi).2
          obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show θ i.1 - ε < θ i.1 by linarith)
          obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show θ i.1 < θ i.1 + ε by linarith)
          refine ⟨a, b, ⟨ha2, hb1⟩, fun _ x hx => hball ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · obtain ⟨a, ha⟩ := exists_rat_lt (θ i.1)
          obtain ⟨b, hb⟩ := exists_rat_gt (θ i.1)
          exact ⟨a, b, ⟨ha, hb⟩, fun h => absurd h hi⟩
      choose a b _ habV using hrat
      have hqsub : box ⟨m, a, b⟩ ⊆ U := by
        intro φ hφ
        apply hIsub
        intro i hi
        have him : i < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
        exact habV ⟨i, him⟩ hi (hφ ⟨i, him⟩)
      exact hne ⟨⟨⟨m, a, b⟩, hqsub⟩⟩
    simp [hUempty]

theorem main : OMA.R_mo_265431_R1.H2 := by
  rintro ⟨p, hp_pos, hp⟩ R hK hC hI
  let E : Set (ℕ → ℝ) := {θ | 0 < volume (⋂ n : ℕ, region R θ n)}
  have hE : MeasurableSet E := measurableSet_pos_vol hK hC hI
  rw [ae_iff]
  show angleStream Eᶜ = 0
  by_contra hne0
  have hpos_compl : 0 < angleStream Eᶜ := pos_iff_ne_zero.mpr hne0
  have hr_pos : 0 < p * angleStream Eᶜ := ENNReal.mul_pos (ne_of_gt hp_pos) hne0
  let μE : Measure (ℕ → ℝ) := angleStream.restrict E
  have hμE_compl : μE Eᶜ = 0 := by
    simp [μE, Measure.restrict_apply hE.compl]
  obtain ⟨U, hEcU, hUopen, hμEU_lt⟩ :=
    Measure.OuterRegular.outerRegular (μ := μE) hE.compl (p * angleStream Eᶜ) (by rwa [hμE_compl])
  have h1 : p * angleStream Eᶜ ≤ p * angleStream U := by
    gcongr
  have h2 : p * angleStream U ≤ angleStream (E ∩ U) :=
    open_bound hK hC hI hp U hUopen
  have h3 : angleStream (E ∩ U) = μE U := by
    rw [Measure.restrict_apply hUopen.measurableSet, Set.inter_comm]
  exact not_lt_of_ge (le_trans h1 (h3 ▸ h2)) hμEU_lt

end OMA.P_mo_265431_R1_H2

theorem OMA.solution : OMA.R_mo_265431_R1.H2 := OMA.P_mo_265431_R1_H2.main
