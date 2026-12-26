import OMAStatements.S_mo_488598
open Set Metric Filter Topology OMA.S_mo_488598

namespace DiskAux

lemma propagate {S U : Set ℂ} (e : OpenPartialHomeomorph ℂ ℂ)
    (ht : e.target = ball 0 1)
    (he : ∀ w ∈ e.source, w ∈ S ↔ (e w).im = 0)
    (ho : IsOpen U) (hf : frontier U ⊆ S)
    {x y : ℂ} (hx : x ∈ e.source) (hc : x ∈ closure U)
    (hy : y ∈ e.source) (hs : y ∈ S) : y ∈ closure U := by
  let L := {z : ℂ | z.im < 0}
  let R := {z : ℂ | 0 < z.im}
  have axis (w : ℂ) (hw : w ∈ e.source) (hz : (e w).im = 0)
      (A : Set ℂ) (ha : A = L ∨ A = R) :
      w ∈ closure (e.symm '' (e.target ∩ A)) := by
    have hm : e w ∈ closure A := by
      rcases ha with rfl | rfl
      · unfold L
        rw [Complex.closure_setOfPred_im_lt]
        exact hz.le
      · unfold R
        rw [Complex.closure_setOfPred_lt_im]
        exact hz.ge
    simpa only [e.left_inv hw] using
      (e.symm.continuousAt (e.map_source hw)).continuousWithinAt.mem_closure_image
        (e.open_target.inter_closure ⟨e.map_source hw, hm⟩)
  have pick : ∃ w ∈ e.source, w ∈ U ∧ (e w).im ≠ 0 := by
    obtain ⟨w, hw, hu⟩ := _root_.mem_closure_iff.mp hc _ e.open_source hx
    by_cases hz : (e w).im = 0
    · obtain ⟨_, hv, v, ⟨hvt, hvl⟩, rfl⟩ :=
        _root_.mem_closure_iff.mp (axis w hw hz L (.inl rfl)) _ ho hu
      exact ⟨_, e.map_target hvt, hv, by rw [e.right_inv hvt]; exact ne_of_lt hvl⟩
    exact ⟨w, hw, hu, hz⟩
  obtain ⟨w, hw, hu, hn⟩ := pick
  have side (A : Set ℂ) (ha : A = L ∨ A = R) (ha' : Convex ℝ A)
      (hw' : e w ∈ A) : y ∈ closure U := by
    have cv : Convex ℝ e.target := ht.symm ▸ convex_ball _ _
    have pc := (cv.inter ha').isPreconnected.image e.symm
      (e.continuousOn_symm.mono inter_subset_left)
    apply closure_mono _ (axis y hy ((he y hy).mp hs) A ha)
    apply pc.subset_of_closure_inter_subset ho
    · exact ⟨w, ⟨_, ⟨e.map_source hw, hw'⟩, e.left_inv hw⟩, hu⟩
    rintro _ ⟨hc', v, ⟨hv, hv'⟩, rfl⟩
    by_contra h
    have hz := (he _ (e.map_target hv)).mp (hf ⟨hc', fun hi => h (interior_subset hi)⟩)
    rw [e.right_inv hv] at hz
    rcases ha with rfl | rfl
    · exact (ne_of_lt hv') hz
    · exact (ne_of_gt hv') hz
  rcases hn.lt_or_gt with h | h
  · exact side L (.inl rfl) (convex_halfSpace_lt Complex.imLm.isLinear 0) h
  · exact side R (.inr rfl) (convex_halfSpace_gt Complex.imLm.isLinear 0) h

lemma impossible {Γ : AddSubgroup ℂ} (γ : C(ℝ, ℂ))
    (hγ : ∀ t, γ (t + 1) = γ t + 1)
    {K : Set ℂ} (hk : IsCompact K) (hne : K.Nonempty)
    (hr : K ⊆ closure (interior K))
    (flat : LocallyFlat ((QuotientAddGroup.mk (s := Γ)) ⁻¹'
      (QuotientAddGroup.mk '' range γ)))
    (hf : frontier K ⊆ (QuotientAddGroup.mk (s := Γ)) ⁻¹'
      (QuotientAddGroup.mk '' range γ)) : False := by
  obtain ⟨x, hx, hm⟩ := hk.exists_isMaxOn hne Complex.continuous_re.continuousOn
  have hfx : x ∈ frontier K := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hx, closure_mono (s := {z : ℂ | x.re < z.re}) ?_ ?_⟩
    · intro z hz h
      exact (not_lt_of_ge (show z.re ≤ x.re from hm h)) hz
    · rw [Complex.closure_setOfPred_lt_re]; exact le_refl x.re
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hf hfx
  let f := fun r : ℝ => γ r + (x - γ t)
  have fc : Continuous f := γ.continuous.add continuous_const
  have ft : f t = x := by unfold f; abel
  have fs (r : ℝ) : QuotientAddGroup.mk (s := Γ) (f r) ∈
      QuotientAddGroup.mk (s := Γ) '' range γ := by
    refine ⟨_, ⟨r, rfl⟩, QuotientAddGroup.eq.mpr ?_⟩
    convert QuotientAddGroup.eq.mp ht using 1
    unfold f
    abel
  have cl : IsClopen (f ⁻¹' frontier K) := by
    refine ⟨isClosed_frontier.preimage fc, isOpen_iff_mem_nhds.mpr ?_⟩
    intro r hr'
    obtain ⟨e, he, hb, ha⟩ := flat _ (fs r)
    filter_upwards [fc.continuousAt (e.open_source.mem_nhds he)] with s hs
    change f r ∈ frontier K at hr'
    have h1 := hr (hk.isClosed.frontier_subset hr')
    rw [frontier_eq_closure_inter_closure] at hr'
    change f s ∈ frontier K
    rw [frontier_eq_closure_inter_closure]
    refine ⟨closure_mono interior_subset
      (propagate e hb ha isOpen_interior (frontier_interior_subset.trans hf) he h1 hs (fs s)),
      propagate e hb ha hk.isClosed.isOpen_compl (by rw [frontier_compl]; exact hf)
        he hr'.2 hs (fs s)⟩
  have h : f (t + 1) ∈ frontier K :=
    show t + 1 ∈ f ⁻¹' frontier K from
      (cl.eq_univ ⟨t, show f t ∈ frontier K by rwa [ft]⟩).symm ▸ mem_univ _
  have hh : f (t + 1) = x + 1 := by unfold f; rw [hγ]; abel
  rw [hh] at h
  have := hm (hk.isClosed.frontier_subset h)
  norm_num at this

end DiskAux

theorem OMA.solution : type_of% @OMA.S_mo_488598.main := by
  classical
  intro Γ hΓ _ γ hγ hflat u hu hhol hboundary
  let D := closedBall (0 : ℂ) 1
  let B := ball (0 : ℂ) 1
  let p := QuotientAddGroup.mk (s := Γ)
  have cov : IsCoveringMap p := by
    apply IsAddQuotientCoveringMap.isCoveringMap (G := Γ)
    apply (QuotientAddGroup.isQuotientMap_mk Γ).isAddQuotientCoveringMap_of_addSubgroup Γ hΓ
    intro a b
    rw [add_comm]
    exact QuotientAddGroup.eq
  have h0 : (0 : ℂ) ∈ D := mem_closedBall_self zero_le_one
  have cv : Convex ℝ D := convex_closedBall _ _
  let := cv.contractibleSpace ⟨0, h0⟩
  let := cv.locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (u 0)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := cov.existsUnique_continuousMap_lifts
    ⟨D.domRestrict u, continuousOn_iff_continuous_domRestrict.mp hu⟩ ⟨0, h0⟩ a ha
  let f := fun z : ℂ => if hz : z ∈ D then F ⟨z, hz⟩ else 0
  have fe (z) (hz : z ∈ D) : f z = F ⟨z, hz⟩ := dif_pos hz
  have fc : ContinuousOn f D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr (fun z => (fe z z.property).symm)
  have fp (z) (hz : z ∈ D) : p (f z) = u z := by
    rw [fe z hz]
    exact congrFun hF ⟨z, hz⟩
  have sub : B ⊆ D := ball_subset_closedBall
  have fa : AnalyticOnNhd ℂ f B := by
    intro z hz
    obtain ⟨V, g, ho, hv, hs, hg, hp⟩ := hhol z hz
    let c := f z - g z
    have hc : p c = 0 := by
      change QuotientAddGroup.mk (s := Γ) (f z - g z) = 0
      rw [QuotientAddGroup.mk_sub, hp z hv, show QuotientAddGroup.mk (s := Γ) (f z) = _ from fp z (sub hz), sub_self]
    have ag : AnalyticAt ℂ (fun w => g w + c) z := (hg z hv).add analyticAt_const
    apply ag.congr
    obtain ⟨W, hw, hwz, hi⟩ := cov.isLocalHomeomorph.isLocallyInjective (f z)
    have hw' : g z + c ∈ W := by simpa [c] using hwz
    have ca := (fc.mono sub).continuousAt (isOpen_ball.mem_nhds hz)
    filter_upwards [ho.mem_nhds hv, ca (hw.mem_nhds hwz),
      ag.continuousAt (hw.mem_nhds hw')] with w hwa hwb hwc
    apply hi hwc hwb
    change QuotientAddGroup.mk (s := Γ) (g w + c) = p (f w)
    rw [QuotientAddGroup.mk_add, hp w hwa, fp w (sub (hs hwa))]
    exact add_eq_left.mpr hc
  have dense : f '' D ⊆ closure (f '' B) := by
    rintro _ ⟨z, hz, rfl⟩
    apply (fc z hz |>.mono sub).mem_closure_image
    unfold B
    rwa [closure_ball _ one_ne_zero]
  rcases fa.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with
    ⟨b, hb⟩ | op
  · have eq (z) (hz : z ∈ D) : f z = b := by
      have h : f '' B ⊆ {b} := by
        rintro _ ⟨w, hw, rfl⟩
        exact hb w hw
      exact closure_minimal h isClosed_singleton (dense (mem_image_of_mem f hz))
    intro z hz
    rw [← fp z hz, ← fp 0 h0, eq z hz, eq 0 h0]
  have hk : IsCompact (f '' D) := (isCompact_closedBall _ _).image_of_continuousOn fc
  have inside : f '' B ⊆ interior (f '' D) :=
    interior_maximal (image_mono sub) (op B Subset.rfl isOpen_ball)
  exfalso
  apply DiskAux.impossible γ hγ hk ⟨_, mem_image_of_mem f h0⟩
    (dense.trans (closure_mono inside)) hflat
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hk.isClosed.frontier_subset hw
  have hn : z ∉ B := fun h => hw.2 (inside (mem_image_of_mem f h))
  have hs : z ∈ sphere (0 : ℂ) 1 := le_antisymm (mem_closedBall.mp hz)
    (le_of_not_gt hn)
  change p (f z) ∈ p '' range γ
  rw [fp z hz]
  exact hboundary hs
