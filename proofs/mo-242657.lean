import OMAStatements.S_mo_242657

-- Credit: @pankajarm

open Set Filter Function Metric TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators ENNReal lp

namespace OMA.P_mo_242657

noncomputable section

open OMA.S_mo_242657

private theorem uncountableHilbert_not_secondCountable :
    ¬ SecondCountableTopology UncountableHilbert := by
  classical
  intro h
  let e (i : ℝ) : UncountableHilbert := lp.single 2 i 1
  have hdist : ∀ i j : ℝ, i ≠ j → 1 ≤ dist (e i) (e j) := by
    intro i j hij
    have hnorm := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (e i - e j) i
    rw [dist_eq_norm]
    have hc : (e i - e j) i = 1 := by
      change e i i - e j i = 1
      have hi : e i i = 1 := lp.single_apply_self (E := fun _ : ℝ => ℝ) 2 i 1
      have hj : e j i = 0 := lp.single_apply_ne (E := fun _ : ℝ => ℝ) 2 j 1 hij
      rw [hi, hj, sub_zero]
    simpa [hc] using hnorm
  let U (i : ℝ) : Set UncountableHilbert := ball (e i) (1 / 2)
  have hU : Pairwise (Disjoint on U) := by
    intro i j hij
    change Disjoint (U i) (U j)
    rw [Set.disjoint_left]
    intro x hi hj
    change dist x (e i) < 1 / 2 at hi
    change dist x (e j) < 1 / 2 at hj
    have ht := dist_triangle (e i) x (e j)
    rw [dist_comm (e i) x] at ht
    linarith [hdist i j hij]
  have hreals := hU.countable_of_isOpen_disjoint (fun _ => isOpen_ball)
    (fun i => ⟨e i, mem_ball_self (by norm_num)⟩)
  exact Cardinal.not_countable_real (countable_univ_iff.mpr hreals)

private theorem uncountableHilbert_not_finiteDimensional :
    ¬ FiniteDimensional ℝ UncountableHilbert := by
  intro h
  let e : (Fin (Module.finrank ℝ UncountableHilbert) → ℝ) ≃L[ℝ] UncountableHilbert :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  exact uncountableHilbert_not_secondCountable e.symm.toHomeomorph.secondCountableTopology

section Bumps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem localBump [RegularSpace M] {c : M} {U : Set M} (hU : U ∈ 𝓝 c) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧
      (∀ x, f x ∈ Icc 0 1) ∧ tsupport f ⊆ U ∧ f =ᶠ[𝓝 c] 1 := by
  classical
  let e := chartAt E c
  have hc : c ∈ e.source := mem_chart_source E c
  obtain ⟨V, ⟨hcV, hVo⟩, hV⟩ := (hasBasis_opens_closure c).mem_iff.mp
    (inter_mem hU (e.open_source.mem_nhds hc))
  have hVs : V ⊆ e.source := subset_closure.trans (hV.trans inter_subset_right)
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp
    ((e.isOpen_image_of_subset_source hVo hVs).mem_nhds (mem_image_of_mem _ hcV))
  let b : ContDiffBump (e c) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : M → ℝ := e.source.indicator (fun x => b (e x))
  have hfs : support f ⊆ V := by
    intro x hx
    have hxe : x ∈ e.source := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    have hbx : b (e x) ≠ 0 := by
      change f x ≠ 0 at hx
      rwa [show f x = b (e x) from indicator_of_mem hxe (fun y => b (e y))] at hx
    have hxball : e x ∈ ball (e c) r := by
      rw [← b.support_eq]
      exact hbx
    obtain ⟨y, hyV, hyx⟩ := hrV hxball
    exact (e.injOn (hVs hyV) hxe hyx) ▸ hyV
  have hft : tsupport f ⊆ U ∩ e.source := (closure_mono hfs).trans hV
  have heq (x : M) (hx : x ∈ e.source) :
      (fun y => b (e y)) =ᶠ[𝓝 x] f := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact (indicator_of_mem hy (fun y => b (e y))).symm
  refine ⟨f, contMDiff_of_tsupport (fun x hx => ?_), ?_, hft.trans inter_subset_left, ?_⟩
  · have hx' := (hft hx).2
    apply ContMDiffAt.congr_of_eventuallyEq _ (heq x hx').symm
    have he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e x := by
      simpa only [extChartAt_coe, modelWithCornersSelf_coe, id_comp, e]
        using (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (x := c) hx')
    exact b.contDiffAt.contMDiffAt.comp x he
  · intro x
    by_cases hx : x ∈ e.source
    · rw [show f x = b (e x) from indicator_of_mem hx _]
      exact ⟨b.nonneg, b.le_one⟩
    · rw [show f x = 0 from indicator_of_notMem hx _]
      exact ⟨le_rfl, zero_le_one⟩
  · have hb : b =ᶠ[𝓝 (e c)] 1 := b.eventuallyEq_one
    exact ((heq c hc).symm.trans (hb.comp_tendsto (e.continuousAt hc).tendsto))

end Bumps

section Interpolation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [RegularSpace M]

private theorem sum_weights (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, p i * ∏ j ∈ Finset.range i, (1 - p j)) =
      1 - ∏ j ∈ Finset.range n, (1 - p j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.prod_range_succ]
    ring

/-- On a Lindelöf open set, a sequence of local bumps gives a smooth separator. -/
private theorem chartSeparator {D P C : Set M} (hDl : IsLindelof D)
    (hPo : IsOpen P) (hCc : IsClosed C) (hCP : C ⊆ P) (hPD : closure P ⊆ D) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f ∧
      (∀ x, f x ∈ Icc 0 1) ∧ tsupport f ⊆ closure P ∧ EqOn f 1 C := by
  classical
  let A (x : M) : Set M := if x ∈ P then P else Cᶜ
  have hAx (x : M) : A x ∈ 𝓝 x := by
    by_cases hx : x ∈ P
    · simpa [A, hx] using hPo.mem_nhds hx
    · simpa [A, hx] using hCc.isOpen_compl.mem_nhds (show x ∈ Cᶜ from fun h => hx (hCP h))
  choose b hbsm hb01 hbsub hbone using fun x => localBump (E := E) (hAx x)
  let W (x : M) : Set M := interior {y | b x y = 1}
  have hWx (x : M) : x ∈ W x := mem_interior_iff_mem_nhds.mpr (hbone x)
  have hWone {x y : M} (hy : y ∈ W x) : b x y = 1 :=
    interior_subset (s := {z : M | b x z = 1}) hy
  by_cases hM : Nonempty M
  · letI := hM
    obtain ⟨a, ha⟩ := hDl.indexed_countable_subcover W (fun _ => isOpen_interior)
      (fun x _ => mem_iUnion_of_mem x (hWx x))
    -- A bump equal to one on a neighborhood makes all later weights vanish there.
    let w (n : ℕ) (x : M) : ℝ :=
      b (a n) x * ∏ j ∈ Finset.range n, (1 - b (a j) x)
    let g (n : ℕ) (x : M) : ℝ := if a n ∈ P then w n x else 0
    let f (x : M) : ℝ := ∑ᶠ n, g n x
    have hwsm (n : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (w n) :=
      (hbsm (a n)).mul
        (contMDiff_finsetProd fun j _ => contMDiff_const.sub (hbsm (a j)))
    have hgsm (n : ℕ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (g n) := by
      by_cases hn : a n ∈ P
      · simpa [g, hn] using hwsm n
      · simpa [g, hn] using (contMDiff_const (c := (0 : ℝ)) :
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : M => (0 : ℝ)))
    have hw0 (n : ℕ) (x : M) : 0 ≤ w n x :=
      mul_nonneg (hb01 _ _).1 (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hb01 _ _).2)
    have hg0 (n : ℕ) (x : M) : 0 ≤ g n x := by
      by_cases hn : a n ∈ P <;> simp [g, hn, hw0]
    have hgw (n : ℕ) (x : M) : g n x ≤ w n x := by
      by_cases hn : a n ∈ P <;> simp [g, hn, hw0]
    have hgs {x : M} (hx : x ∉ P) (n : ℕ) : g n x = 0 := by
      by_cases hn : a n ∈ P
      · have hbx : b (a n) x = 0 := by
          by_contra hne
          exact hx (by simpa [A, hn] using hbsub (a n) (subset_closure hne))
        simp [g, hn, w, hbx]
      · simp [g, hn]
    have hft : tsupport f ⊆ closure P := by
      apply closure_mono
      intro x hx
      by_contra h
      exact hx (by simp [f, hgs h])
    have hsum {x : M} {k : ℕ} (hx : x ∈ W (a k)) :
        f x = ∑ n ∈ Finset.range (k + 1), g n x := by
      apply finsum_eq_finsetSum_of_support_subset
      intro n hn
      apply Finset.mem_range.mpr
      by_contra h
      have hk : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hp : ∏ j ∈ Finset.range n, (1 - b (a j) x) = 0 :=
        Finset.prod_eq_zero hk (by rw [hWone hx, sub_self])
      exact hn (by simp [g, w, hp])
    have htotal {x : M} {k : ℕ} (hx : x ∈ W (a k)) :
        ∑ n ∈ Finset.range (k + 1), w n x = 1 := by
      rw [show (∑ n ∈ Finset.range (k + 1), w n x) =
        1 - ∏ j ∈ Finset.range (k + 1), (1 - b (a j) x) from
        sum_weights (fun n => b (a n) x) (k + 1)]
      have hprod : ∏ j ∈ Finset.range (k + 1), (1 - b (a j) x) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k)) (by rw [hWone hx, sub_self])
      rw [hprod, sub_zero]
    refine ⟨f, contMDiff_of_tsupport (fun x hx => ?_), ?_, hft, ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (ha (hPD (hft hx)))
      apply ContMDiffAt.congr_of_eventuallyEq
        (contMDiffAt_finsetSum fun n _ => (hgsm n).contMDiffAt)
      filter_upwards [isOpen_interior.mem_nhds hk] with y hy using hsum hy
    · intro x
      by_cases hx : x ∈ D
      · obtain ⟨k, hk⟩ := mem_iUnion.mp (ha hx)
        rw [hsum hk]
        refine ⟨Finset.sum_nonneg fun n _ => hg0 n x, ?_⟩
        exact (Finset.sum_le_sum fun n _ => hgw n x).trans (htotal hk).le
      · have hxP : x ∉ P := fun h => hx (hPD (subset_closure h))
        simp [f, hgs hxP]
    · intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp (ha (hPD (subset_closure (hCP hx))))
      have he (n : ℕ) : g n x = w n x := by
        by_cases hn : a n ∈ P
        · simp [g, hn]
        · have hz : b (a n) x = 0 := by
            by_contra hne
            exact (show x ∈ Cᶜ by simpa [A, hn] using hbsub (a n) (subset_closure hne)) hx
          simp [g, hn, w, hz]
      change f x = 1
      rw [hsum hk]
      simpa only [he] using htotal hk
  · letI : IsEmpty M := not_nonempty_iff.mp hM
    exact ⟨0, contMDiff_const, isEmptyElim, fun x _ => isEmptyElim x, fun x _ => isEmptyElim x⟩

end Interpolation

private theorem hilbertPartitions (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [ParacompactSpace M] :
    HasSmoothPartitions E M := by
  classical
  intro ι U hUo hUc
  let e (x : M) := chartAt E x
  let D (x : M) := (e x).source
  have hDo (x : M) : IsOpen (D x) := (e x).open_source
  have hDl (x : M) : IsLindelof (D x) := by
    have : SecondCountableTopology E := inferInstance
    have : SecondCountableTopology (D x) := (e x).secondCountableTopology_source
    exact isLindelof_iff_isLindelof_univ.mpr isLindelof_univ
  choose k hk using (iUnion_eq_univ_iff.mp hUc)
  have hcover : (⋃ x, D x ∩ U (k x)) = univ :=
    iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_chart_source E x, hk x⟩
  obtain ⟨V, hVo, hVc, hVf, hVsub⟩ := precise_refinement
    (fun x => D x ∩ U (k x)) (fun x => (hDo x).inter (hUo (k x))) hcover
  obtain ⟨P, hPc, hPo, hPsub⟩ := exists_iUnion_eq_closure_subset hVo hVf.point_finite hVc
  have hPf : LocallyFinite P := hVf.subset fun x => subset_closure.trans (hPsub x)
  obtain ⟨C, hCc, hCo, hCsub⟩ := exists_iUnion_eq_closure_subset hPo hPf.point_finite hPc
  choose f hfsm hf01 hfsub hfone using
    fun x => chartSeparator (E := E) (hDl x) (hPo x) isClosed_closure (hCsub x)
      ((hPsub x).trans ((hVsub x).trans inter_subset_left))
  let B : BumpCovering M M univ :=
    ⟨fun x => ⟨f x, (hfsm x).continuous⟩,
      hVf.subset (fun x => subset_closure.trans ((hfsub x).trans (hPsub x))),
      fun x y => (hf01 x y).1, fun x y => (hf01 x y).2, fun y _ => by
        have hy : y ∈ ⋃ x, C x := by simp [hCc]
        obtain ⟨x, hx⟩ := mem_iUnion.mp hy
        exact ⟨x, ((hfone x).mono subset_closure).eventuallyEq_of_mem ((hCo x).mem_nhds hx)⟩⟩
  have hB : B.IsSubordinate (fun x => U (k x)) :=
    fun x => (hfsub x).trans ((hPsub x).trans ((hVsub x).trans inter_subset_right))
  let p := B.toSmoothPartitionOfUnity hfsm
  have hp := hB.toSmoothPartitionOfUnity hfsm
  -- Sum the functions assigned to each member of the original cover.
  let g (i : ι) (x : M) (y : M) : ℝ := if k x = i then p x y else 0
  let q (i : ι) (y : M) : ℝ := ∑ᶠ x, g i x y
  have hgsub (i : ι) (x : M) : support (g i x) ⊆ support (p x) := by
    by_cases hx : k x = i <;> simp [g, hx]
  have hgfin (i : ι) : LocallyFinite (fun x => support (g i x)) :=
    p.locallyFinite.subset (hgsub i)
  have hglabel {i : ι} {x y : M} (hy : y ∈ support (g i x)) : k x = i := by
    by_contra hn
    simp [g, hn] at hy
  have hqsub (i : ι) : support (q i) ⊆ ⋃ x, support (g i x) := by
    intro y hy
    by_contra hn
    have hz (x : M) : g i x y = 0 :=
      notMem_support.mp (fun h => hn (mem_iUnion_of_mem x h))
    exact hy (by simp [q, hz])
  have hqfin : LocallyFinite (fun i => support (q i)) := by
    intro y
    obtain ⟨T, hyT, hT⟩ := p.locallyFinite y
    refine ⟨T, hyT, (hT.image k).subset ?_⟩
    rintro i ⟨z, hz, hzT⟩
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hqsub i hz)
    exact ⟨x, ⟨z, hgsub i x hx, hzT⟩, hglabel hx⟩
  have hqsm (i : ι) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (q i) := by
    apply contMDiff_finsum _ (hgfin i)
    intro x
    by_cases hx : k x = i
    · simpa [g, hx] using (p x).contMDiff
    · simpa [g, hx] using (contMDiff_const (c := (0 : ℝ)) :
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun _ : M => (0 : ℝ)))
  have hq0 (i : ι) (y : M) : 0 ≤ q i y := by
    apply finsum_nonneg
    intro x
    by_cases hx : k x = i <;> simp [g, hx, p.nonneg]
  have hqsum (y : M) : ∑ᶠ i, q i y = 1 := by
    let S := p.finsupport y
    have hS : support (fun x => p x y) ⊆ (S : Set M) := by
      intro x hx
      exact (p.mem_finsupport y).mpr hx
    have hqeq (i : ι) : q i y = ∑ x ∈ S.filter (fun x => k x = i), p x y := by
      rw [Finset.sum_filter]
      apply finsum_eq_finsetSum_of_support_subset
      exact fun x hx => hS (hgsub i x hx)
    have hS' : support (fun i => q i y) ⊆ (S.image k : Set ι) := by
      intro i hi
      obtain ⟨x, hx⟩ := mem_iUnion.mp (hqsub i hi)
      exact Finset.mem_image.mpr ⟨x, hS (hgsub i x hx), hglabel hx⟩
    rw [finsum_eq_finsetSum_of_support_subset _ hS']
    simp_rw [hqeq]
    rw [Finset.sum_fiberwise_of_maps_to (fun x => Finset.mem_image_of_mem k)]
    exact p.sum_finsupport y (mem_univ y)
  refine ⟨⟨fun i => ⟨q i, hqsm i⟩, hqfin, hq0, fun y _ => hqsum y,
    fun y => (hqsum y).le⟩, fun i => ?_⟩
  change closure (support (q i)) ⊆ U i
  refine (closure_mono (hqsub i)).trans ?_
  rw [(hgfin i).closure_iUnion]
  refine iUnion_subset fun x => ?_
  by_cases hx : k x = i
  · have heq : g i x = fun y => p x y := by
      funext y
      simp [g, hx]
    rw [heq, ← hx]
    exact hp x
  · simp [g, hx]

end

end OMA.P_mo_242657

open OMA.P_mo_242657 in
theorem OMA.solution : type_of% @OMA.S_mo_242657.main :=
  ⟨inferInstance, inferInstance, uncountableHilbert_not_finiteDimensional,
    uncountableHilbert_not_secondCountable, hilbertPartitions⟩
