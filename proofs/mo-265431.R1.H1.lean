import OMAReductions.R_mo_265431_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_265431_R1_H1

open OMA.S_mo_265431 MeasureTheory Filter Topology Complex
open scoped Real

private lemma rotateAbout_neg_rotateAbout (c : ℂ) (θ : ℝ) (z : ℂ) :
    rotateAbout c (-θ) (rotateAbout c θ z) = z := by
  simp [rotateAbout, exp_neg]

private lemma rotateAbout_convex (c : ℂ) (θ : ℝ) {S : Set ℂ} (hS : Convex ℝ S) :
    Convex ℝ (rotateAbout c θ '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hS hx hy ha hb hab, ?_⟩
  simp only [rotateAbout, real_smul]
  linear_combination (exp (θ * I) * c - c) * (by exact_mod_cast hab : (a : ℂ) + b = 1)

private lemma rotateAbout_mem_interior (c : ℂ) (θ : ℝ) {S : Set ℂ} (hc : c ∈ interior S) :
    c ∈ interior (rotateAbout c θ '' S) := by
  rw [Set.image_eq_preimage_of_inverse (rotateAbout_neg_rotateAbout c θ)
    fun z => by simpa using rotateAbout_neg_rotateAbout c (-θ) z]
  exact preimage_interior_subset_interior_preimage (by unfold rotateAbout; fun_prop)
    (by simp [rotateAbout, hc])

private lemma centroid_mem_interior {S : Set ℂ} (hK : IsCompact S) (hC : Convex ℝ S)
    (hI : (interior S).Nonempty) : centroid S ∈ interior S := by
  obtain ⟨x, hx⟩ := hI
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_interior.mem_nhds hx)
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hK.measure_lt_top⟩
  have h0 := (Measure.restrict_eq_self _ (hb.trans interior_subset)).trans_ne
    (Metric.measure_closedBall_pos volume x hε).ne'
  have hi : Integrable id (volume.restrict S) := continuous_id.continuousOn.integrableOn_compact hK
  have := hC.average_mem_interior_of_set h0 (ae_restrict_mem hK.isClosed.measurableSet) hi
    (hb ((convex_closedBall x ε).set_average_mem Metric.isClosed_closedBall h0 (measure_ne_top _ _)
      (ae_restrict_mem measurableSet_closedBall) hi.integrableOn))
  rwa [average, Measure.restrict_apply_univ, integral_smul_measure, ENNReal.toReal_inv] at this

private lemma region_succ_sub {R : Set ℂ} {θ : ℕ → ℝ} {n : ℕ} : region R θ (n + 1) ⊆
    region R θ n ∩ rotateAbout (centroid (region R θ n)) (θ n) '' region R θ n := by
  simp only [region]
  split_ifs
  exacts [subset_rfl, Set.empty_subset _]

private lemma region_invariants {R : Set ℂ} (hK : IsCompact R) (hC : Convex ℝ R)
    (hI : (interior R).Nonempty) (θ : ℕ → ℝ) (n : ℕ) :
    IsCompact (region R θ n) ∧ Convex ℝ (region R θ n) ∧ (interior (region R θ n)).Nonempty := by
  induction n with
  | zero => exact ⟨hK, hC, hI⟩
  | succ n ih =>
    obtain ⟨hK, hC, hI⟩ := ih
    have hc := centroid_mem_interior hK hC hI
    simp only [region, hK.measure_lt_top, Measure.measure_pos_of_nonempty_interior volume hI,
      and_self, ↓reduceIte, interior_inter]
    exact ⟨hK.inter_right (hK.image (by unfold rotateAbout; fun_prop)).isClosed,
      hC.inter (rotateAbout_convex _ _ hC), _, hc, rotateAbout_mem_interior _ _ hc⟩

private lemma ae_tail_dense : ∀ᵐ θ ∂angleStream, ∀ p q : ℚ, (0 : ℝ) ≤ p → (p : ℝ) < q →
    (q : ℝ) ≤ 2 * π → ∃ᶠ n in atTop, θ n ∈ Set.Ioo (p : ℝ) q := by
  simp only [ae_all_iff, eventually_imp_distrib_left, frequently_atTop]
  intro p q ha hab hb N
  have h : angleLaw (Set.Ioo (p : ℝ) q) ≠ 0 := by
    rw [angleLaw, Measure.smul_apply, Measure.restrict_eq_self _
      (Set.Ioo_subset_Ico_self.trans (Set.Ico_subset_Ico ha hb)), Real.volume_Ioo, smul_eq_mul]
    exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  refine ae_iff.2 (le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    ((prob_compl_eq_one_sub measurableSet_Ioo).trans_lt
      (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h))) fun M => ?_) bot_le)
  calc _ ≤ angleStream (Set.pi (Finset.Ico N (N + M) : Set ℕ) fun _ => (Set.Ioo (p : ℝ) q)ᶜ) :=
        measure_mono fun θ hθ n hn h => by exact hθ ⟨n, (Finset.mem_Ico.1 hn).1, h⟩
    _ = _ := (Measure.infinitePi_pi _ fun _ _ => measurableSet_Ioo.compl).trans (by simp)

theorem main : OMA.R_mo_265431_R1.H1 := by
  intro R hK hC hI
  filter_upwards [ae_tail_dense] with θ hd hpos
  have hKn := fun n => (region_invariants hK hC hI θ n).1
  have hA : Antitone (region R θ) :=
    antitone_nat_of_succ_le fun n => region_succ_sub.trans Set.inter_subset_left
  set L := ⋂ n, region R θ n
  have hL : IsCompact L :=
    hK.of_isClosed_subset (isClosed_iInter fun n => (hKn n).isClosed) (Set.iInter_subset _ 0)
  have hc : Tendsto (fun n => centroid (region R θ n)) atTop (𝓝 (centroid L)) :=
    (((ENNReal.tendsto_toReal hL.measure_lt_top.ne).comp (tendsto_measure_iInter_atTop
      (fun n => (hKn n).isClosed.measurableSet.nullMeasurableSet) hA ⟨0, hK.measure_lt_top.ne⟩)).inv₀
      (ENNReal.toReal_pos hpos.ne' hL.measure_lt_top.ne).ne').smul
      (hA.tendsto_setIntegral (fun n => (hKn n).isClosed.measurableSet)
        (continuous_id.continuousOn.integrableOn_compact hK))
  set c := centroid L
  have hrot : ∀ α : ℝ, 0 ≤ α → α < 2 * π → ∀ z ∈ L, rotateAbout c (-α) z ∈ L := by
    intro α h0 h1 z hz
    obtain ⟨n, hn, hθ⟩ := (mapClusterPt_iff_frequently.2 fun s hs => by
      obtain ⟨b, hb, hbs⟩ := exists_Ico_subset_of_mem_nhds' hs h1
      obtain ⟨p, hp, hpb⟩ := exists_rat_btwn hb.1
      obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
      exact (hd p q (h0.trans hp.le) hpq (hqb.le.trans hb.2)).mono fun n h =>
        hbs ⟨(hp.trans h.1).le, h.2.trans hqb⟩ : MapClusterPt α atTop θ).tendsto_subseq
    refine Set.mem_iInter.2 fun m => (hKn m).isClosed.mem_of_tendsto
      (((by unfold rotateAbout; fun_prop : Continuous fun p : ℂ × ℝ => rotateAbout p.1 (-p.2) z).tendsto
        (c, α)).comp ((hc.comp hn.tendsto_atTop).prodMk_nhds hθ)) ?_
    filter_upwards [hn.tendsto_atTop.eventually_ge_atTop m] with j hj
    obtain ⟨w, hw, rfl⟩ := (region_succ_sub (Set.mem_iInter.1 hz (n j + 1))).2
    simpa [rotateAbout_neg_rotateAbout] using hA hj hw
  obtain ⟨z₀, hz₀, hm⟩ := hL.exists_isMaxOn (nonempty_of_measure_ne_zero hpos.ne')
    (by fun_prop : ContinuousOn (fun z => ‖z - c‖) L)
  have hs : L ⊆ Metric.closedBall c ‖z₀ - c‖ := fun z hz => mem_closedBall_iff_norm.2 (hm hz)
  have hr : 0 < ‖z₀ - c‖ := not_le.1 fun h =>
    hpos.ne' (((Metric.subsingleton_closedBall c h).anti hs).measure_zero _)
  refine ⟨c, _, hr, hs.antisymm ?_⟩
  rw [← convexHull_sphere_eq_closedBall c hr.le]
  refine convexHull_min (fun w hw => ?_) (convex_iInter fun n => (region_invariants hK hC hI θ n).2.1)
  obtain ⟨β, hβ⟩ := (norm_eq_one_iff ((w - c) / (z₀ - c))).1
    (by rw [norm_div, mem_sphere_iff_norm.1 hw, div_self hr.ne'])
  obtain ⟨h0, h1⟩ := toIocMod_mem_Ioc Real.two_pi_pos (-(2 * π)) β
  have := hrot (-toIocMod Real.two_pi_pos (-(2 * π)) β) (by linarith) (by linarith) z₀ hz₀
  rwa [neg_neg, rotateAbout, toIocMod, ofReal_sub, ofReal_zsmul, ofReal_mul, ofReal_ofNat,
    exp_mul_I_periodic.sub_zsmul_eq, hβ, div_mul_cancel₀ _ (norm_pos_iff.1 hr), add_sub_cancel] at this

end OMA.P_mo_265431_R1_H1

theorem OMA.solution : OMA.R_mo_265431_R1.H1 := OMA.P_mo_265431_R1_H1.main
