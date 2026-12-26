import OMAStatements.S_mo_512297

open OMA.S_mo_512297 OMA.S_mo_512297.PolygonPair
open Set Metric Filter
open scoped OnePoint Topology NNReal ENNReal

namespace OMA.P_mo_512297

lemma grid_dense : DenseRange grid :=
  Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
    Complex.equivRealProdCLM.symm.continuous

lemma chart_eval {D : Set Sphere} {s : SC} {u : Sphere → ℂ}
    (h : chart D s u) : evaluable D s u := by
  obtain ⟨hu, hinv, hforward, hc, _⟩ := h
  refine ⟨?_, ?_⟩
  · intro hx
    have he := (hinv ∞ hx).2
    by_contra hz
    simp [SC.point, hz] at he
  intro x hx
  obtain ⟨hw, he⟩ := hinv ↑x hx
  constructor
  · intro δ hδ
    let V : Set Sphere := ((↑) : ℂ → Sphere) '' ball x δ
    have hV : V ∈ 𝓝 (s.point (u ↑x)) := by
      rw [he]
      exact (OnePoint.isOpen_image_coe.mpr isOpen_ball).mem_nhds ⟨x, mem_ball_self hδ, rfl⟩
    obtain ⟨A, hA, hAV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hc _ hw hV)
    have hd : u ↑x ∈ closure (ball (0 : ℂ) 1 ∩ range grid) := by
      apply closure_mono (grid_dense.open_subset_closure_inter isOpen_ball) |>.trans_eq closure_closure
      rwa [closure_ball _ one_ne_zero]
    obtain ⟨w, hw, hwA⟩ := (mem_closure_iff_frequently.mp hd).and_eventually hA |>.exists
    obtain ⟨q, rfl⟩ := hw.2
    obtain ⟨y, hy, eq⟩ := hAV ⟨hwA, ball_subset_closedBall hw.1⟩
    exact ⟨q, hw.1, y, eq.symm, mem_ball'.mp hy⟩
  · intro k ε hε
    have ht : ContinuousOn (fun y : ℂ => u (y : Sphere) ^ k)
        (((↑) : ℂ → Sphere) ⁻¹' closure D) :=
      (hu.1.pow k).comp OnePoint.continuous_coe.continuousOn (fun _ hy => hy)
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (ht x hx) ε hε
    refine ⟨δ, hδ, fun q hq y hy hxy => ?_⟩
    obtain ⟨hyD, hyu⟩ := hforward _ (ball_subset_closedBall hq)
    rw [hy] at hyD hyu
    rw [← hyu]
    exact hb hyD (by rwa [dist_comm])

lemma pullback_regular {D : Set Sphere} {s : SC} {u f : Sphere → ℂ}
    (h : chart D s u) (hf : regular D f) :
    ContinuousOn (f ∘ s.point) (closedBall 0 1) ∧
      DifferentiableOn ℂ (f ∘ s.point) (ball 0 1) := by
  obtain ⟨_, _, hforward, hc, hchart⟩ := h
  refine ⟨hf.1.comp hc (fun w hw => (hforward w hw).1), fun w hw => ?_⟩
  obtain ⟨hwD, v, hv, he | ⟨hv0, he⟩⟩ := hchart w hw
  · have hmem : (v w : Sphere) ∈ D := by rwa [he.eq_of_nhds] at hwD
    exact ((hf.2.1 (v w) hmem).comp w hv).congr_of_eventuallyEq
      (he.fun_comp f) |>.differentiableWithinAt
  · have hmem : (∞ : Sphere) ∈ D := by
      simpa [he.eq_of_nhds, hv0, reciprocalChart] using hwD
    have hdiff := hf.2.2 hmem
    rw [← hv0] at hdiff
    exact (hdiff.comp w hv).congr_of_eventuallyEq (he.fun_comp f) |>.differentiableWithinAt

lemma disk_approx {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ → ℂ, ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖f w - ∑ k ∈ Finset.range n, c k * w ^ k‖ < ε := by
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hc)
    (ε / 2) (by positivity)
  obtain ⟨a, ha, ha1⟩ := exists_between (show max 0 (1 - δ) < 1 by
    exact max_lt (by norm_num) (by linarith))
  have ha0 : 0 < a := (le_max_left _ _).trans_lt ha
  have had : 1 - a < δ := by linarith [lt_of_le_of_lt (le_max_right 0 (1 - δ)) ha]
  let b : ℝ≥0 := ⟨(a + 1) / 2, by positivity⟩
  have hab : a < (b : ℝ) := by change a < (a + 1) / 2; linarith
  have hb1 : (b : ℝ≥0∞) < 1 := by
    exact_mod_cast (show (b : ℝ) < 1 by change (a + 1) / 2 < 1; linarith)
  let p := cauchyPowerSeries f 0 1
  have hp : HasFPowerSeriesOnBall f p 0 1 :=
    Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (R := 1) countable_empty
      (by simpa using hc) (fun z hz => hd z (by simpa using hz.1) |>.differentiableAt
        (isOpen_ball.mem_nhds (by simpa using hz.1))) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hp.tendstoUniformlyOn hb1) (ε / 2) (by positivity))
  refine ⟨fun k => p k (fun _ => 1) * (a : ℂ) ^ k, N, fun n hn w hw => ?_⟩
  have hw1 : ‖w‖ ≤ 1 := by simpa [dist_eq_norm] using hw
  have haw : (a : ℂ) * w ∈ ball (0 : ℂ) b := by
    rw [mem_ball_iff_norm, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha0]
    exact (mul_le_of_le_one_right ha0.le hw1).trans_lt hab
  have hwa : dist w ((a : ℂ) * w) < δ := by
    rw [dist_eq_norm, ← one_sub_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha1)]
    exact (mul_le_of_le_one_right (by linarith) hw1).trans_lt had
  have h₁ := hcont w hw _ (ball_subset_closedBall
    (ball_subset_ball (show (b : ℝ) ≤ 1 by change (a + 1) / 2 ≤ 1; linarith) haw)) hwa
  have h₂ := hN n hn _ haw
  simp only [zero_add, FormalMultilinearSeries.partialSum] at h₂
  have term (k : ℕ) :
      p k (fun _ => (a : ℂ) * w) = p k (fun _ => 1) * (a : ℂ) ^ k * w ^ k := by
    simpa only [mul_one, Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_pow,
      mul_comm, mul_left_comm, mul_assoc] using
      (p k).map_smul_univ (fun _ => (a : ℂ) * w) (fun _ => 1)
  simp_rw [term] at h₂
  rw [← dist_eq_norm]
  exact (dist_triangle _ ((fun z => f z) ((a : ℂ) * w)) _).trans_lt (by linarith)

lemma regular_zero (D : Set Sphere) : regular D 0 :=
  ⟨continuousOn_const, fun _ _ => differentiableAt_const _, fun _ => differentiableAt_const _⟩

lemma regular_pow {D : Set Sphere} {f : Sphere → ℂ} (h : regular D f) (k : ℕ) :
    regular D (fun x => f x ^ k) :=
  ⟨h.1.pow k, fun z hz => (h.2.1 z hz).pow k, fun hz => (h.2.2 hz).pow k⟩

lemma regular_add {D : Set Sphere} {f g : Sphere → ℂ} (hf : regular D f) (hg : regular D g) :
    regular D (f + g) :=
  ⟨hf.1.add hg.1, fun z hz => (hf.2.1 z hz).add (hg.2.1 z hz),
    fun hz => (hf.2.2 hz).add (hg.2.2 hz)⟩

lemma regular_smul {D : Set Sphere} {f : Sphere → ℂ} (hf : regular D f) (c : ℂ) :
    regular D (c • f) :=
  ⟨hf.1.const_smul c, fun z hz => (hf.2.1 z hz).const_smul c,
    fun hz => (hf.2.2 hz).const_smul c⟩

end OMA.P_mo_512297

open OMA.P_mo_512297

theorem OMA.solution : type_of% @OMA.S_mo_512297.main := by
  intro U hU s t hs ht
  have hmono : Monotone (trial s.coord t.coord) :=
    fun m n hmn => Submodule.span_mono (union_subset_union
      (image_mono (fun _ hk => lt_of_lt_of_le hk hmn))
      (image_mono (fun _ hk => lt_of_lt_of_le hk hmn)))
  refine ⟨fun w hw k => ⟨by simp [left, (hs.2.2.1 w hw).2],
    by simp [right, (ht.2.2.1 w hw).2]⟩, chart_eval hs, chart_eval ht, hmono, ?_, ?_⟩
  · intro n
    refine ⟨FiniteDimensional.span_of_finite _ (((finite_Iio n).image _).union
      ((finite_Iio n).image _)), fun q hq => ?_⟩
    induction hq using Submodule.span_induction with
    | mem q hq =>
      rcases hq with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
      · exact ⟨regular_pow hs.1 k, regular_zero _⟩
      · exact ⟨regular_zero _, regular_pow ht.1 k⟩
    | zero => exact ⟨regular_zero _, regular_zero _⟩
    | add a b ha hb h₁ h₂ => exact ⟨regular_add h₁.1 h₂.1, regular_add h₁.2 h₂.2⟩
    | smul c a ha h₁ => exact ⟨regular_smul h₁.1 c, regular_smul h₁.2 c⟩
  · intro p hp ε hε
    obtain ⟨h₁, h₂⟩ := pullback_regular hs hp.1
    obtain ⟨h₃, h₄⟩ := pullback_regular ht hp.2
    obtain ⟨a, A, ha⟩ := disk_approx h₁ h₂ (show 0 < ε / 2 by positivity)
    obtain ⟨b, B, hb⟩ := disk_approx h₃ h₄ (show 0 < ε / 2 by positivity)
    refine ⟨max A B, fun n hn => ?_⟩
    let q := ∑ k ∈ Finset.range n, (a k • left s.coord k + b k • right t.coord k)
    have hq : q ∈ trial s.coord t.coord n := by
      refine Submodule.sum_mem _ fun k hk => Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Or.inl ⟨k, Finset.mem_range.mp hk, rfl⟩))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Or.inr ⟨k, Finset.mem_range.mp hk, rfl⟩))
    have hleft x (hx : x ∈ closure U) : ‖p.1 x - q.1 x‖ < ε / 2 := by
      simpa [q, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, left, right, (hs.2.1 x hx).2, smul_eq_mul] using
        ha n ((le_max_left A B).trans hn) _ (hs.2.1 x hx).1
    have hright x (hx : x ∈ closure (Outside U)) : ‖p.2 x - q.2 x‖ < ε / 2 := by
      simpa [q, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, left, right, (ht.2.1 x hx).2, smul_eq_mul] using
        hb n ((le_max_right A B).trans hn) _ (ht.2.1 x hx).1
    refine ⟨q, hq, hleft, hright, fun x hx => ?_⟩
    have h := norm_sub_le (p.1 x - q.1 x) (p.2 x - q.2 x)
    rw [show jump p x - jump q x = (p.1 x - q.1 x) - (p.2 x - q.2 x) by
      unfold jump; ring]
    linarith [hleft x hx.1, hright x hx.2]
