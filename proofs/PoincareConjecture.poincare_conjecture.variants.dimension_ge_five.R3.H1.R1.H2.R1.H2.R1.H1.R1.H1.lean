import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1

/-! A compact manifold in Euclidean space is a neighborhood retract.
Each chart gives an ambient map that fixes K and sends a neighborhood of
the chart center into K. A finite composition works near every point of K. -/

open Set Topology
open scoped ContinuousMap

private lemma chartMap {n d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) K] (x : K) :
    ∃ f : C(Fin d → ℝ, Fin d → ℝ), EqOn f id K ∧ f ⁻¹' K ∈ 𝓝 x.val := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let c := chartAt E x
  have hx : x ∈ c.source := mem_chart_source E x
  obtain ⟨U, ho, hu⟩ := isOpen_induced_iff.mp c.open_source
  have hU : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U from hu.symm ▸ hx
  obtain ⟨D, hd, hc, hs⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hU)
  have hsrc : ∀ y : K, y.val ∈ D → y ∈ c.source := by
    intro y hy
    rw [← hu]
    exact hs hy
  -- Extend chart coordinates from K ∩ D to the ambient space.
  let t := (Subtype.val : K → Fin d → ℝ) ⁻¹' D
  let a : C(t, E) := ⟨fun y => c y.val, continuousOn_iff_continuous_domRestrict.mp
    (c.continuousOn.mono (fun y hy => hsrc y hy))⟩
  let := TietzeExtension.of_homeo (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  obtain ⟨g, hg⟩ := a.exists_extension' (hK.isClosedEmbedding_subtypeVal.comp
    (hc.preimage (continuous_subtype_val (p := (· ∈ K)))).isClosedEmbedding_subtypeVal)
  have he (y : K) (hy : y.val ∈ D) : g y.val = c y := congrFun hg (⟨y,hy⟩ : t)
  have htarget : g x.val ∈ c.target := by rw [he x (mem_of_mem_nhds hd)]; exact c.map_source hx
  obtain ⟨B, hb, hbc, hbs⟩ := exists_mem_nhds_isClosed_subset
    (Filter.inter_mem hd (g.continuous.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds htarget)))
  -- Paste the inverse chart on B to the identity on K before extending again.
  let r := fun y => (c.symm (g y)).val
  let p := K.piecewise id r
  have hp : EqOn p id K := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hpr : EqOn p r B := by
    intro y hy
    by_cases h : y ∈ K
    · rw [hp h]
      have hD := (hbs hy).1
      exact (congrArg Subtype.val ((congrArg c.symm (he ⟨y,h⟩ hD)).trans
        (c.left_inv (hsrc ⟨y,h⟩ hD)))).symm
    · exact piecewise_eq_of_notMem _ _ _ h
  have hr : ContinuousOn r B := continuous_subtype_val.comp_continuousOn
    (c.continuousOn_symm.comp g.continuous.continuousOn fun _ hy => (hbs hy).2)
  have hcont := (continuousOn_id.congr hp).union_of_isClosed (hr.congr hpr) hK hbc
  obtain ⟨f,hf⟩ := ContinuousMap.exists_restrict_eq (hK.union hbc)
    (⟨_, continuousOn_iff_continuous_domRestrict.mp hcont⟩ : C(↥(K ∪ B), Fin d → ℝ))
  have hfp : EqOn f p (K ∪ B) := fun y hy => DFunLike.congr_fun hf ⟨y,hy⟩
  refine ⟨f, fun y hy => (hfp (Or.inl hy)).trans (hp hy), Filter.mem_of_superset hb ?_⟩
  intro y hy
  rw [mem_preimage, hfp (Or.inr hy), hpr hy]
  exact (c.symm (g y)).property

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n d K hK inst
  choose f hf hn using chartMap (n := n) hK.isClosed
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun x hx => interior (f ⟨x,hx⟩ ⁻¹' K))
    (fun x hx => interior_mem_nhds.mpr (hn ⟨x,hx⟩))
  have build (t : Finset K) : ∃ g : C(Fin d → ℝ, Fin d → ℝ), EqOn g id K ∧
      ∀ x : K, ∀ i ∈ t, x.val ∈ interior (f i ⁻¹' K) → g ⁻¹' K ∈ 𝓝 x.val := by
    induction t using Finset.induction_on with
    | empty => exact ⟨ContinuousMap.id _, fun _ _ => rfl, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨g,hg,h⟩ := ih
      refine ⟨(f i).comp g, fun y hy => by simp only [ContinuousMap.comp_apply, hg hy, id_eq, hf i hy], ?_⟩
      intro x j hj hu
      rcases Finset.mem_insert.mp hj with rfl | hj
      · change g ⁻¹' (f j ⁻¹' K) ∈ 𝓝 x.val
        apply g.continuous.continuousAt.preimage_mem_nhds
        rw [hg x.property, id_eq]
        exact mem_interior_iff_mem_nhds.mp hu
      · exact Filter.mem_of_superset (h x j hj hu) fun y hy => by
          change f i (g y) ∈ K
          rwa [hf i hy]
  obtain ⟨g,hg,h⟩ := build s
  refine ⟨interior (g ⁻¹' K), isOpen_interior, ?_,
    ⟨fun y => ⟨g y.val, show y.val ∈ g ⁻¹' K from interior_subset y.property⟩, by fun_prop⟩,
    fun x => Subtype.ext (hg x.property)⟩
  intro y hy
  obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp (hs hy)
  exact mem_interior_iff_mem_nhds.mpr (h ⟨y,hy⟩ i hi hiy)
