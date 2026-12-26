import OMAStatements.S_mo_419306

-- Credit: @pankajarm

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_419306

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B]

/-- Smoothness is tested within the full interval, even at its endpoints. -/
def LiftsOn (π : M → B) (γ : ℝ → B) (S U : Set ℝ) (f : ℝ → M) : Prop :=
  ∀ t ∈ S, t ∈ U →
    ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ f S t ∧ π (f t) = γ t

lemma interval_nhdsWithin {S T : Set ℝ} {c : ℝ} (h : T ∈ 𝓝[S] c) :
    ∃ d > 0, S ∩ Ioo (c - d) (c + d) ⊆ T := by
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
  exact ⟨d, hd, by simpa only [inter_comm S, ← Real.ball_eq_Ioo] using hsub⟩

variable {π : M → B} {x : M}

/-- In these charts the projection is the first component of a linear equivalence. -/
lemma chart_first (h : IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ π x)
    {z : E} (hz : z ∈ h.domChart.target) :
    h.codChart (π (h.domChart.symm z)) = (h.equiv z).1 := by
  have hz' : z ∈ (h.domChart.extend 𝓘(ℝ, E)).target := by
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨z, hz, rfl⟩
  exact h.writtenInCharts hz'

lemma chart_first_apply (h : IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ π x)
    {p : M} (hp : p ∈ h.domChart.source) :
    (h.equiv (h.domChart p)).1 = h.codChart (π p) := by
  rw [← chart_first h (h.domChart.map_source hp), h.domChart.left_inv hp]

lemma project_chart_inverse (h : IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ π x)
    {z : E} (hz : z ∈ h.domChart.target) {y : B} (hy : y ∈ h.codChart.source)
    (hcoord : (h.equiv z).1 = h.codChart y) :
    π (h.domChart.symm z) = y := by
  apply h.codChart.injOn (h.source_subset_preimage_source (h.domChart.map_target hz)) hy
  exact (chart_first h hz).trans hcoord

/-- A submersion chart gives a local lift with constant fiber coordinate. -/
lemma local_lift (hπ : ∀ x, IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ π x)
    (hsurj : Surjective π) {γ : ℝ → B} {S : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ S) {c : ℝ} (hc : c ∈ S) :
    ∃ l r : ℝ, l < c ∧ c < r ∧ ∃ f : ℝ → M, LiftsOn (E := E) π γ S (Ioo l r) f := by
  obtain ⟨p, hp⟩ := hsurj (γ c)
  let h := hπ p
  let z : ℝ → E := fun t =>
    h.equiv.symm (h.codChart (γ t), (h.equiv (h.domChart p)).2)
  have hz : z c = h.domChart p := by
    dsimp [z]
    rw [← hp, ← chart_first_apply h h.mem_domChart_source]
    exact h.equiv.symm_apply_apply _
  have hbase : γ c ∈ h.codChart.source := hp ▸ h.mem_codChart_source
  have hbaseN : (fun t => γ t ∈ h.codChart.source) ∈ 𝓝[S] c :=
    (hγ c hc).continuousWithinAt (h.codChart.open_source.mem_nhds hbase)
  have zsmooth : ∀ t ∈ S, γ t ∈ h.codChart.source → ContDiffWithinAt ℝ ∞ z S t := by
    intro t ht hbt
    have hd := contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hbt
    have hcomp := hd.comp_contMDiffWithinAt t (hγ t ht)
    exact h.equiv.symm.contDiff.contDiffAt.comp_contDiffWithinAt t
      (hcomp.contDiffWithinAt.prodMk contDiffWithinAt_const)
  have hzN : (fun t => z t ∈ h.domChart.target) ∈ 𝓝[S] c :=
    (zsmooth c hc hbase).continuousWithinAt
      (h.domChart.open_target.mem_nhds (hz ▸ h.domChart.map_source h.mem_domChart_source))
  obtain ⟨d, hd, hsub⟩ := interval_nhdsWithin (inter_mem hbaseN hzN)
  refine ⟨c - d, c + d, by linarith, by linarith, h.domChart.symm ∘ z, ?_⟩
  intro t ht ht'
  obtain ⟨htb, htz⟩ := hsub ⟨ht, ht'⟩
  have hsmooth := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas htz
  refine ⟨hsmooth.comp_contMDiffWithinAt t (zsmooth t ht htb).contMDiffWithinAt, ?_⟩
  apply project_chart_inverse h htz htb
  exact congrArg Prod.fst (h.equiv.apply_symm_apply _)

/-- Lifts that agree at one point can be joined by interpolation in a submersion chart. -/
lemma join_lifts (hπ : ∀ x, IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ π x)
    {γ : ℝ → B} {S : Set ℝ} {l c u r : ℝ} {f g : ℝ → M}
    (hf : LiftsOn (E := E) π γ S (Iio u) f) (hg : LiftsOn (E := E) π γ S (Ioo l r) g)
    (hc : c ∈ S) (hlc : l < c) (hcu : c < u) (hcr : c < r) (heq : f c = g c) :
    ∃ w : ℝ → M, LiftsOn (E := E) π γ S (Iio r) w := by
  classical
  let h := hπ (f c)
  let p : ℝ → E := h.domChart ∘ f
  let q : ℝ → E := h.domChart ∘ g
  have hs : f c ∈ h.domChart.source := h.mem_domChart_source
  have ht : p c ∈ h.domChart.target := h.domChart.map_source hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (h.domChart.open_target.mem_nhds ht)
  have hpsmooth : ∀ t ∈ S, t < u → f t ∈ h.domChart.source →
      ContDiffWithinAt ℝ ∞ p S t := by
    intro t hts htu htf
    have hchart := contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas htf
    exact (hchart.comp_contMDiffWithinAt t (hf t hts htu).1).contDiffWithinAt
  have hqsmooth : ∀ t ∈ S, t ∈ Ioo l r → g t ∈ h.domChart.source →
      ContDiffWithinAt ℝ ∞ q S t := by
    intro t hts htlr htg
    have hchart := contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas htg
    exact (hchart.comp_contMDiffWithinAt t (hg t hts htlr).1).contDiffWithinAt
  have hgs : g c ∈ h.domChart.source := heq ▸ hs
  have hpball : (fun t => p t ∈ Metric.ball (p c) ε) ∈ 𝓝[S] c :=
    (hpsmooth c hc hcu hs).continuousWithinAt (Metric.ball_mem_nhds _ hε)
  have hqball : (fun t => q t ∈ Metric.ball (p c) ε) ∈ 𝓝[S] c := by
    have hpq : q c = p c := congrArg h.domChart heq.symm
    exact (hqsmooth c hc ⟨hlc, hcr⟩ hgs).continuousWithinAt
      (Metric.isOpen_ball.mem_nhds (hpq ▸ Metric.mem_ball_self hε))
  let T : Set ℝ := (Iio u ∩ Ioo l r) ∩
    ((f ⁻¹' h.domChart.source ∩ g ⁻¹' h.domChart.source) ∩
      (p ⁻¹' Metric.ball (p c) ε ∩ q ⁻¹' Metric.ball (p c) ε))
  have hT : T ∈ 𝓝[S] c := by
    refine inter_mem (mem_nhdsWithin_of_mem_nhds
      ((isOpen_Iio.inter isOpen_Ioo).mem_nhds ⟨hcu, hlc, hcr⟩)) ?_
    exact inter_mem (inter_mem
      ((hf c hc hcu).1.continuousWithinAt (h.domChart.open_source.mem_nhds hs))
      ((hg c hc ⟨hlc, hcr⟩).1.continuousWithinAt (h.domChart.open_source.mem_nhds hgs)))
      (inter_mem hpball hqball)
  obtain ⟨d, hd, hsub⟩ := interval_nhdsWithin hT
  let L := c - d / 2
  let R := c + d / 2
  let J := Ioo (c - d) (c + d)
  have hL : c - d < L := by dsimp [L]; linarith
  have hLR : L < R := by dsimp [L, R]; linarith
  have hR : R < c + d := by dsimp [R]; linarith
  let k : ℝ → ℝ := fun t => Real.smoothTransition ((t - L) / (R - L))
  have hk : ContDiff ℝ ∞ k :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hk0 : ∀ t ≤ L, k t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hLR.le))
  have hk1 : ∀ t, R ≤ t → k t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (sub_pos.mpr hLR)).2 (by simpa using sub_le_sub_right ht L))
  let z : ℝ → E := fun t => (1 - k t) • p t + k t • q t
  let v : ℝ → M := h.domChart.symm ∘ z
  have hv : LiftsOn (E := E) π γ S J v := by
    intro t hts htj
    obtain ⟨⟨htu, htI⟩, ⟨htf, htg⟩, htp, htq⟩ := hsub ⟨hts, htj⟩
    have hz : z t ∈ h.domChart.target :=
      hball (convex_ball (p c) ε htp htq (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (Real.smoothTransition.nonneg _) (sub_add_cancel 1 (k t)))
    have hzsm : ContDiffWithinAt ℝ ∞ z S t :=
      ((contDiffWithinAt_const.sub hk.contDiffWithinAt).smul (hpsmooth t hts htu htf)).add
        (hk.contDiffWithinAt.smul (hqsmooth t hts htI htg))
    have hchart := contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hz
    refine ⟨hchart.comp_contMDiffWithinAt t hzsm.contMDiffWithinAt, ?_⟩
    have hpt : (h.equiv (p t)).1 = h.codChart (γ t) := by
      change (h.equiv (h.domChart (f t))).1 = _
      rw [chart_first_apply h htf, (hf t hts htu).2]
    have hqt : (h.equiv (q t)).1 = h.codChart (γ t) := by
      change (h.equiv (h.domChart (g t))).1 = _
      rw [chart_first_apply h htg, (hg t hts htI).2]
    apply project_chart_inverse h hz
    · rw [← (hf t hts htu).2]
      exact h.source_subset_preimage_source htf
    · let A : E →L[ℝ] F := (ContinuousLinearMap.fst ℝ F h.complement).comp
          h.equiv.toContinuousLinearMap
      change A ((1 - k t) • p t + k t • q t) = h.codChart (γ t)
      rw [map_add, map_smul, map_smul, show A (p t) = _ from hpt, show A (q t) = _ from hqt,
        ← add_smul, sub_add_cancel, one_smul]
  let w : ℝ → M := fun t => if t < L then f t else if R < t then g t else v t
  have hwJ : EqOn w v (S ∩ J) := by
    intro t ht
    have hmem := hsub ht
    by_cases htl : t < L
    · simp [w, htl, v, z, hk0 t htl.le, p, h.domChart.left_inv hmem.2.1.1]
    · by_cases htr : R < t
      · simp [w, htl, htr, v, z, hk1 t htr.le, q, h.domChart.left_inv hmem.2.1.2]
      · simp [w, htl, htr]
  refine ⟨w, ?_⟩
  intro t hts htr
  by_cases htl : t < L
  · have htu : t < u := lt_trans (show t < c by dsimp [L] at htl; linarith) hcu
    refine ⟨(hf t hts htu).1.congr_of_eventuallyEq ?_ (if_pos htl), ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htl)] with y hy
      exact if_pos hy
    · simpa only [w, if_pos htl] using (hf t hts htu).2
  · by_cases hrt : R < t
    · have hlt : l < t := lt_trans hlc (show c < t by dsimp [R] at hrt; linarith)
      have htw : w t = g t := by simp [w, htl, hrt]
      refine ⟨(hg t hts ⟨hlt, htr⟩).1.congr_of_eventuallyEq ?_ htw, ?_⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrt)] with y hy
        have hyR : R < y := hy
        have hy' : ¬ y < L := not_lt.mpr (hLR.le.trans hyR.le)
        simp [w, hy', hyR]
      · rw [htw]
        exact (hg t hts ⟨hlt, htr⟩).2
    · have htj : t ∈ J := ⟨hL.trans_le (le_of_not_gt htl), (le_of_not_gt hrt).trans_lt hR⟩
      have hnear : S ∩ J ∈ 𝓝[S] t :=
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds htj))
      refine ⟨(hv t hts htj).1.congr_of_eventuallyEq (hwJ.eventuallyEq_of_mem hnear)
        (hwJ ⟨hts, htj⟩), ?_⟩
      rw [hwJ ⟨hts, htj⟩]
      exact (hv t hts htj).2

/-- The set of points reached by a lift from the left endpoint is open and closed. -/
lemma lift_interval (hπ : ∀ x, IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ π x)
    (hsurj : Surjective π)
    (halign : ∀ p q : M, π p = π q →
      ∃ φ : M → M, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ ∧ φ q = p ∧ ∀ z, π (φ z) = π z)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → B}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ γ (Icc a b)) :
    ∃ f : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ f (Icc a b) ∧
      ∀ t ∈ Icc a b, π (f t) = γ t := by
  let S := Icc a b
  let A : Set S := {t | ∃ u : ℝ, (t : ℝ) < u ∧ ∃ f : ℝ → M, LiftsOn (E := E) π γ S (Iio u) f}
  have ha : (⟨a, left_mem_Icc.mpr hab⟩ : S) ∈ A := by
    obtain ⟨l, r, hl, hr, f, hf⟩ := local_lift hπ hsurj hγ (left_mem_Icc.mpr hab)
    refine ⟨r, hr, f, fun t ht htr => hf t ht ⟨hl.trans_le ht.1, htr⟩⟩
  have ho : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨u, hu, f, hf⟩
    apply mem_of_superset ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds hu)
    intro y hy
    exact ⟨u, hy, f, hf⟩
  have hclosed : IsClosed A := by
    apply closure_subset_iff_isClosed.mp
    intro t ht
    obtain ⟨l, r, hlt, htr, g, hg⟩ := local_lift hπ hsurj hγ t.property
    obtain ⟨c, hc, hgood⟩ :=
      mem_closure_iff_nhds.mp ht _ ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds
        (show (t : ℝ) ∈ Ioo l r from ⟨hlt, htr⟩))
    obtain ⟨u, hcu, f, hf⟩ := hgood
    have hc' : (c : ℝ) ∈ Ioo l r := hc
    obtain ⟨φ, hφ, hφeq, hφπ⟩ := halign (f c) (g c)
      ((hf c c.property hcu).2.trans (hg c c.property hc').2.symm)
    have hg' : LiftsOn (E := E) π γ S (Ioo l r) (φ ∘ g) := by
      intro y hy hy'
      exact ⟨(hφ (g y)).comp_contMDiffWithinAt y (hg y hy hy').1,
        (hφπ (g y)).trans (hg y hy hy').2⟩
    obtain ⟨w, hw⟩ := join_lifts hπ hf hg' c.property hc'.1 hcu hc'.2 hφeq.symm
    exact ⟨r, htr, w, hw⟩
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hA : A = univ := IsClopen.eq_univ ⟨hclosed, ho⟩ ⟨_, ha⟩
  have hb : (⟨b, right_mem_Icc.mpr hab⟩ : S) ∈ A := by rw [hA]; trivial
  obtain ⟨u, hu, f, hf⟩ := hb
  exact ⟨f, fun t ht => (hf t ht (ht.2.trans_lt hu)).1,
    fun t ht => (hf t ht (ht.2.trans_lt hu)).2⟩

end OMA.P_mo_419306

open OMA.S_mo_419306 OMA.P_mo_419306

theorem OMA.solution : type_of% @OMA.S_mo_419306.main := by
  intro EG EM EB G M
  intros
  rename_i hf hπ a b hab γ hγ
  apply lift_interval hπ (show Surjective (orbitProjection G M) from Quotient.mk_surjective) _ hab hγ
  intro p q hpq
  obtain ⟨g, hg⟩ := Quotient.exact hpq
  refine ⟨(g • ·), ContMDiffSMul.contMDiff_const_smul (I := 𝓘(ℝ, EG)) g, hg, ?_⟩
  intro z
  exact MulAction.orbitRel.Quotient.quotient_smul_eq
