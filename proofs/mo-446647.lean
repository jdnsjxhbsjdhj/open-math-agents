import OMAStatements.S_mo_446647

/-
图像紧化和 Baire 论证的思路来自 B. Vejnar 主页上的
Erdős space does not embed into the pseudo-arc
https://www.karlin.mff.cuni.cz/~vejnar/ai/erdos.pdf
这里直接考察开集内能由子连续统相连的点对，并用坐标偏序证明有界开闭集必为空。
-/

open OMA.S_mo_446647 Set Filter Topology
open scoped lp

namespace ErdosObstruction

noncomputable section

private def digits : Set ℝ := {x | x = 0 ∨ ∃ k : ℕ, x = 1 / ((k : ℝ) + 1)}

private theorem digitsCompact : IsCompact digits := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range
  have e : digits = insert (0 : ℝ) (range fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    ext x
    exact or_congr_right (exists_congr fun _ => eq_comm)
  exact e.symm ▸ h

private theorem digitsDisconnected : TotallyDisconnectedSpace digits := by
  have rat : ∀ x : digits, (x : ℝ) ∈ range ((↑) : ℚ → ℝ) := by
    rintro ⟨x, hx⟩
    rcases hx with h | ⟨k, h⟩
    · exact ⟨0, by simpa using h.symm⟩
    · exact ⟨1 / ((k : ℚ) + 1), by simpa using h.symm⟩
  have step : ∀ (s : Set digits), IsPreconnected s →
      ∀ x ∈ s, ∀ y ∈ s, (x : ℝ) < (y : ℝ) → False := by
    intro s hs x hx y hy h
    obtain ⟨z, hz, hxz, hzy⟩ := exists_irrational_btwn h
    have hc := hs.image _ (continuous_subtype_val (p := fun x => x ∈ digits)).continuousOn
    have hz' := (isPreconnected_iff_ordConnected.mp hc).out
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (show z ∈ Icc (x : ℝ) (y : ℝ) from
        ⟨hxz.le, hzy.le⟩)
    obtain ⟨w, _, rfl⟩ := hz'
    exact hz (rat w)
  refine ⟨fun s _ hs x hx y hy => Subtype.ext ?_⟩
  exact le_antisymm (le_of_not_gt (step s hs y hy x hx)) (le_of_not_gt (step s hs x hx y hy))

private theorem evalCont (i : ℕ) : Continuous (fun x : ℓ²(ℕ, ℝ) => x i) :=
  (continuous_apply i).comp lp.uniformContinuous_coe.continuous

private theorem erdosComplete : CompleteSpace CompleteErdosSpace := by
  apply IsComplete.completeSpace_coe
  apply IsClosed.isComplete
  change IsClosed {x : ℓ²(ℕ, ℝ) | ∀ i, x i ∈ digits}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => digitsCompact.isClosed.preimage (evalCont i)

private theorem digitNonneg (x : CompleteErdosSpace) (i : ℕ) : 0 ≤ x.val i := by
  rcases x.property i with h | ⟨k, h⟩
  · exact h.ge
  · rw [h]; positivity

-- 逐坐标有序的链在能量有上界时构成 Cauchy 网，其极限给出链的上界。
private theorem maximalPoint {D : Type} [MetricSpace D] [CompleteSpace D] [Nonempty D]
    (a : D → ℕ → ℝ) (ha : ∀ i, Continuous fun x => a x i)
    (w : D → ℝ) (hw : ∀ x, w x ≤ 1)
    (hd : ∀ x y, a x ≤ a y → dist x y ^ 2 ≤ w y - w x) :
    ∃ x, ∀ y, a x ≤ a y → a y ≤ a x := by
  let : Preorder D := Preorder.lift a
  refine exists_maximal_of_nonempty_chains_bounded (r := fun x y : D => x ≤ y) ?_ le_trans
  intro c hc hn
  let : Nonempty c := hn.to_subtype
  let : IsDirectedOrder c := hc.directedOn.isDirectedOrder
  let W := fun z : c => w z.val
  have hb : BddAbove (range W) := ⟨1, forall_mem_range.mpr fun z => hw z.val⟩
  have hC : Cauchy (map ((↑) : c → D) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup
      (show (⨆ z, W z) - (ε / 2)^2 < ⨆ z, W z from sub_lt_self _ (by positivity))
    have hnear (j : c) (hj : i ≤ j) : dist i.val j.val < ε / 2 := by
      have hij : a i.val ≤ a j.val := hj
      have hle := hd _ _ hij
      change dist i.val j.val ^ 2 ≤ W j - W i at hle
      nlinarith [le_ciSup hb j, dist_nonneg (x := i.val) (y := j.val)]
    refine ⟨((↑) : c → D) '' Ici i, image_mem_map (Ici_mem_atTop i), ?_⟩
    rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩
    linarith [dist_triangle_left j.val k.val i.val, hnear j hj, hnear k hk,
      dist_comm i.val j.val, dist_comm i.val k.val]
  obtain ⟨x, hx⟩ := CompleteSpace.complete hC
  refine ⟨x, fun y hy => ?_⟩
  change a y ≤ a x
  intro i
  have ht : Tendsto (fun z : c => a z.val i) atTop (𝓝 (a x i)) :=
    ((ha i).tendsto x).comp (show Tendsto ((↑) : c → D) atTop (𝓝 x) from hx)
  exact ge_of_tendsto ht ((eventually_ge_atTop (⟨y, hy⟩ : c)).mono fun z hz =>
    (show a y ≤ a z.val from hz) i)

private theorem largerPoint (x : CompleteErdosSpace) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : CompleteErdosSpace, dist y x < ε ∧ (∀ i, x.val i ≤ y.val i) ∧ ¬ (∀ i, y.val i ≤ x.val i) := by
  obtain ⟨k, hk⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hε)).exists
  let t : ℝ := 1 / ((k : ℝ) + 1)
  have ht : 0 < t := by unfold t; positivity
  have hzero := (lp.summable_inner (𝕜 := ℝ) x.val x.val).tendsto_atTop_zero
  obtain ⟨i, hi⟩ := (hzero.eventually (gt_mem_nhds (pow_pos ht 2))).exists
  have hsmall : x.val i < t := by
    change inner ℝ (x.val i) (x.val i) < t ^ 2 at hi
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hi
    nlinarith
  let u : ℓ²(ℕ, ℝ) := lp.single 2 i (t - x.val i)
  let z : ℓ²(ℕ, ℝ) := x.val + u
  have zi : z i = t := by simp [z, u]
  have zj (j : ℕ) (h : j ≠ i) : z j = x.val j := by simp [z, u, Pi.single_eq_of_ne h]
  have hz : ∀ j, z j ∈ digits := by
    intro j
    by_cases h : j = i
    · subst j; exact Or.inr ⟨k, zi⟩
    · rw [zj j h]; exact x.property j
  refine ⟨⟨z, hz⟩, ?_, ?_, ?_⟩
  · change dist (x.val + u) x.val < ε
    rw [dist_eq_norm, add_sub_cancel_left, show ‖u‖ = ‖t - x.val i‖ from
      lp.norm_single (by norm_num) _ _, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hsmall)]
    change t < ε at hk
    linarith [digitNonneg x i]
  · intro j
    change x.val j ≤ z j
    by_cases h : j = i
    · subst j; exact hsmall.le.trans zi.ge
    · exact (zj j h).ge
  · intro h
    exact hsmall.not_ge (zi.ge.trans (h i))

private theorem noSmallClopen (s : Set CompleteErdosSpace) (hs : IsClopen s) (hn : s.Nonempty)
    (hb : ∀ x ∈ s, ‖x.val‖ < 1) : False := by
  let := erdosComplete
  let : CompleteSpace s := hs.isClosed.completeSpace_coe
  let : Nonempty s := hn.to_subtype
  let a := fun x : s => (x.val.val : ℓ²(ℕ, ℝ))
  obtain ⟨x, hx⟩ := maximalPoint (fun x : s => ⇑(a x))
    (fun i => (evalCont i).comp (continuous_subtype_val.comp continuous_subtype_val))
    (fun x => ‖a x‖ ^ 2)
    (fun x => by have h : ‖a x‖ < 1 := hb _ x.property; nlinarith [norm_nonneg (a x)])
    (by
      intro x y hxy
      have h : 0 ≤ inner ℝ (a x) (a y - a x) := by
        rw [lp.inner_eq_tsum]
        apply tsum_nonneg
        intro i
        simp only [RCLike.inner_apply, conj_trivial, lp.coeFn_sub, Pi.sub_apply]
        exact mul_nonneg (sub_nonneg.mpr (hxy i)) (digitNonneg x.val i)
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
      change dist (a x) (a y) ^ 2 ≤ _
      rw [dist_eq_norm, norm_sub_sq_real]
      linarith)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs.isOpen x.val x.property
  obtain ⟨y, hy, hxy, hyx⟩ := largerPoint x.val hε
  exact hyx (hx ⟨y, hball hy⟩ hxy)

section Compact

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]

omit [T2Space K] in
private theorem compactComponent {F : Set K} (hF : IsClosed F) {x : K} (hx : x ∈ F) :
    IsCompact (connectedComponentIn F x) := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

-- 在 V 中取一个包含 F 的指定连通分支的相对开闭邻域。
private theorem enclose {F V : Set K} (hF : IsClosed F) (hV : IsOpen V)
    {x : K} (hx : x ∈ F) (hs : connectedComponentIn F x ⊆ V) :
    ∃ C : Set K, IsClosed C ∧ x ∈ C ∧ C ⊆ V ∧
      (∃ W, IsOpen W ∧ C = F ∩ W) ∧ ∀ z ∈ C, connectedComponentIn F z ⊆ C := by
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  let a : F := ⟨x, hx⟩
  let N := {s : Set F // IsClopen s ∧ a ∈ s}
  have : Nonempty N := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  have hdir : Directed (· ⊇ ·) (fun i : N => i.val) := by
    intro i j
    exact ⟨⟨i.val ∩ j.val, i.property.1.inter j.property.1,
      i.property.2, j.property.2⟩, inter_subset_left, inter_subset_right⟩
  have hsub : (⋂ i : N, i.val) ⊆ ((↑) : F → K) ⁻¹' V := by
    rw [connectedComponentIn_eq_image hx, connectedComponent_eq_iInter_isClopen] at hs
    exact image_subset_iff.mp hs
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace hdir
    (fun i => i.property.1.isClosed)
    (fun _ hz => (hV.preimage continuous_subtype_val).mem_nhds (hsub hz))
  refine ⟨((↑) : F → K) '' i.val, (i.property.1.isClosed.isCompact.image
    continuous_subtype_val).isClosed, ⟨a, i.property.2, rfl⟩, image_subset_iff.mpr hi, ?_, ?_⟩
  · obtain ⟨W, hW, he⟩ := IsInducing.subtypeVal.isOpen_iff.mp i.property.1.isOpen
    exact ⟨W, hW, by rw [← he, Subtype.image_preimage_coe]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [connectedComponentIn_eq_image z.property]
    exact image_mono (i.property.1.connectedComponent_subset hz)

variable {U : Set K}

private theorem escapes
    (hn : ∀ C : Set K, IsClopen C → C.Nonempty → C ⊆ U → False)
    {V : Set K} (hV : IsOpen V) (hVU : V ⊆ U) {x : K} (hx : x ∈ V) :
    ¬ connectedComponentIn (closure V) x ⊆ V := by
  intro h
  obtain ⟨C, hc, hxc, hcv, ⟨W, hw, he⟩, _⟩ :=
    enclose isClosed_closure hV (subset_closure hx) h
  have e : C = V ∩ W := by
    exact Subset.antisymm (fun y hy => ⟨hcv hy, (he ▸ hy : y ∈ closure V ∩ W).2⟩)
      (by rw [he]; exact inter_subset_inter subset_closure (Subset.rfl))
  exact hn C ⟨hc, e.symm ▸ hV.inter hw⟩ ⟨x, hxc⟩ (hcv.trans hVU)

private def linked (U : Set K) (x y : K) : Prop :=
  ∃ A : Set K, IsCompact A ∧ IsConnected A ∧ A ⊆ U ∧ x ∈ A ∧ y ∈ A

omit [CompactSpace K] [T2Space K] in
private theorem linked.flip {x y : K} (h : linked U x y) : linked U y x := by
  obtain ⟨A, ha, hc, hu, hx, hy⟩ := h
  exact ⟨A, ha, hc, hu, hy, hx⟩

-- 若 U 内的子连续统 A 从 x 到达 Y，则 x 附近的点也能在 U 内连到 Y。
-- 在 A 的闭邻域中去掉 Y 后，x 的连通分支由嵌套性包含于 A 中。
-- 取相对开闭邻域后，再用 escapes 迫使附近的分支碰到 Y。
private theorem moveLeft (hK : IntersectingSubcontinuaNested K) (hU : IsOpen U)
    (hn : ∀ C : Set K, IsClopen C → C.Nonempty → C ⊆ U → False)
    {X Y D : Set K} (hX : IsOpen X) (hY : IsOpen Y) (hd : Dense D)
    {x y : K} (hx : x ∈ X) (hy : y ∈ Y) (h : linked U x y) :
    ∃ z ∈ X ∩ D, ∃ w ∈ Y, linked U z w := by
  obtain ⟨A, ha, hc, hu, hxa, hya⟩ := h
  by_cases hxy : x ∈ Y
  · obtain ⟨z, hz, hxz, hyz, haz⟩ := hd.exists_mem_open (hX.inter (hY.inter hU))
      ⟨x, hx, hxy, hu hxa⟩
    exact ⟨z, ⟨hxz, hz⟩, z, hyz, {z}, isCompact_singleton, isConnected_singleton,
      singleton_subset_iff.mpr haz, rfl, rfl⟩
  obtain ⟨V, hv, hav, hvu⟩ := normal_exists_closure_subset ha.isClosed hU hu
  let F := closure V \ Y
  have hf : IsClosed F := isClosed_closure.sdiff hY
  have hxf : x ∈ F := ⟨subset_closure (hav hxa), hxy⟩
  have hcf : connectedComponentIn F x ⊆ V := by
    have hsub := hK _ _ (compactComponent hf hxf)
      (isConnected_connectedComponentIn_iff.mpr hxf) ha hc
      ⟨x, mem_connectedComponentIn hxf, hxa⟩
    exact (hsub.resolve_right fun hh => (connectedComponentIn_subset F x (hh hya)).2 hy).trans hav
  obtain ⟨C, _, hxc, hcv, ⟨W, hw, he⟩, hs⟩ := enclose hf hv hxf hcf
  have hxw : x ∈ W := (he ▸ hxc : x ∈ F ∩ W).2
  obtain ⟨z, hz, hxz, hvz, hwz⟩ := hd.exists_mem_open (hX.inter (hv.inter hw))
    ⟨x, hx, hav hxa, hxw⟩
  let B := connectedComponentIn (closure V) z
  have hzb : z ∈ B := mem_connectedComponentIn (subset_closure hvz)
  have hit : (B ∩ Y).Nonempty := by
    by_contra hmiss
    have hbf : B ⊆ F := fun w hb =>
      ⟨connectedComponentIn_subset _ _ hb, fun hyw => hmiss ⟨w, hb, hyw⟩⟩
    have hzc : z ∈ C := by rw [he]; exact ⟨hbf hzb, hwz⟩
    have hbc : B ⊆ connectedComponentIn F z :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hzb hbf
    exact escapes hn hv (subset_closure.trans hvu) hvz (hbc.trans ((hs z hzc).trans hcv))
  obtain ⟨w, hwb, hyw⟩ := hit
  exact ⟨z, ⟨hxz, hz⟩, w, hyw, B, compactComponent isClosed_closure (subset_closure hvz),
    isConnected_connectedComponentIn_iff.mpr (subset_closure hvz),
    (connectedComponentIn_subset _ _).trans hvu, hzb, hwb⟩

private def pairs (U : Set K) : Set (K × K) := {p | linked U p.1 p.2}

private theorem densePairs (hK : IntersectingSubcontinuaNested K) (hU : IsOpen U)
    (hn : ∀ C : Set K, IsClopen C → C.Nonempty → C ⊆ U → False)
    {D : Set K} (ho : IsOpen D) (hd : Dense D) :
    Dense {p : closure (pairs U) | p.val.1 ∈ D ∧ p.val.2 ∈ D} := by
  apply dense_iff_inter_open.mpr
  intro T ht hne
  obtain ⟨W, hw, rfl⟩ := IsInducing.subtypeVal.isOpen_iff.mp ht
  obtain ⟨p, hp⟩ := hne
  obtain ⟨⟨x, y⟩, hwxy, hxy⟩ := mem_closure_iff.mp p.property W hw hp
  obtain ⟨X, Y, hX, hx, hY, hy, hsub⟩ := mem_nhds_prod_iff'.mp (hw.mem_nhds hwxy)
  obtain ⟨z, hz, w, hwy, hzw⟩ := moveLeft hK hU hn hX hY hd hx hy hxy
  obtain ⟨b, hb, a, ha, hba⟩ := moveLeft hK hU hn hY (hX.inter ho) hd hwy hz hzw.flip
  have hab : (a, b) ∈ pairs U := hba.flip
  exact ⟨⟨(a, b), subset_closure hab⟩, hsub ⟨ha.1, hb.1⟩, ha.2, hb.2⟩

-- 完备度量空间的稠密嵌入具有 Gδ 像。
omit [CompactSpace K] in
private theorem imageOpens {M : Type} [MetricSpace M] [CompleteSpace M]
    {j : M → K} (hj : IsDenseInducing j) :
    ∃ D : ℕ → Set K, (∀ n, IsOpen (D n)) ∧ (∀ n, Dense (D n)) ∧
      ∀ z, (∀ n, z ∈ D n) → z ∈ range j := by
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let D := fun n : ℕ => {z : K | ∃ W : Set K, IsOpen W ∧ z ∈ W ∧
    ∀ a ∈ j ⁻¹' W, ∀ b ∈ j ⁻¹' W, dist a b < r n}
  refine ⟨D, ?_, ?_, ?_⟩
  · intro n
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨W, hw, hz, h⟩
    exact mem_of_superset (hw.mem_nhds hz) fun y hy => ⟨W, hw, hy, h⟩
  · intro n
    apply Dense.mono _ hj.dense
    rintro _ ⟨x, rfl⟩
    have hr : 0 < r n / 2 := by unfold r; positivity
    obtain ⟨W, hw, he⟩ := hj.isInducing.isOpen_iff.mp (Metric.isOpen_ball (x := x) (ε := r n / 2))
    have hx : x ∈ j ⁻¹' W := by rw [he]; exact Metric.mem_ball_self hr
    refine ⟨W, hw, hx, ?_⟩
    rw [he]
    intro a ha b hb
    linarith [dist_triangle a x b, Metric.mem_ball.mp ha, Metric.mem_ball.mp hb, dist_comm b x]
  · intro z hz
    have : NeBot (comap j (𝓝 z)) := hj.comap_nhds_neBot z
    have hc : Cauchy (comap j (𝓝 z)) := by
      refine Metric.cauchy_iff.mpr ⟨this, ?_⟩
      intro ε hε
      obtain ⟨n, hn⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (gt_mem_nhds hε)).exists
      obtain ⟨W, hw, hwz, hW⟩ := hz n
      exact ⟨j ⁻¹' W, preimage_mem_comap (hw.mem_nhds hwz),
        fun a ha b hb => (hW a ha b hb).trans hn⟩
    obtain ⟨x, hx⟩ := CompleteSpace.complete hc
    exact ⟨x, tendsto_nhds_unique ((hj.continuous.tendsto x).mono_left hx) tendsto_comap⟩

-- 在点对关系的紧闭包中应用 Baire 定理，得到两端都属于嵌入像的稠密点对集。
-- 两端的坐标相同，故这些点对都在对角线上，整个闭包也在对角线上。
private theorem obstruction {L : Type} [TopologicalSpace L] [T2Space L]
    [TotallyDisconnectedSpace L] (hK : IntersectingSubcontinuaNested K)
    {j : CompleteErdosSpace → K} (hj : IsDenseInducing j) {b : K → L} (hb : Continuous b)
    (hi : Function.Injective (b ∘ j)) : False := by
  have : CompleteSpace CompleteErdosSpace := erdosComplete
  let s := {x : CompleteErdosSpace | ‖x.val‖ < 1}
  have hs : IsOpen s := isOpen_lt continuous_subtype_val.norm continuous_const
  obtain ⟨U, hu, he⟩ := hj.isInducing.isOpen_iff.mp hs
  have hn (C : Set K) (hc : IsClopen C) (hne : C.Nonempty) (hcu : C ⊆ U) : False := by
    obtain ⟨x, hx⟩ := hj.dense.exists_mem_open hc.isOpen hne
    apply noSmallClopen (j ⁻¹' C) (hc.preimage hj.continuous) ⟨x, hx⟩
    intro y hy
    change y ∈ s
    rw [← he]
    exact hcu hy
  obtain ⟨D, ho, hd, him⟩ := imageOpens hj
  let R := closure (pairs U)
  have : CompactSpace R := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let G := fun n => {p : R | p.val.1 ∈ D n ∧ p.val.2 ∈ D n}
  have dg : Dense (⋂ n, G n) := by
    apply dense_iInter_of_isOpen
    · intro n
      exact ((ho n).preimage continuous_subtype_val.fst).inter
        ((ho n).preimage continuous_subtype_val.snd)
    · exact fun n => densePairs hK hu hn (ho n) (hd n)
  have label : R ⊆ {p : K × K | b p.1 = b p.2} := by
    refine closure_minimal ?_ (isClosed_eq (hb.comp continuous_fst) (hb.comp continuous_snd))
    rintro p ⟨A, _, hA, _, hx, hy⟩
    exact (hA.2.image b hb.continuousOn).subsingleton (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy)
  have diag (p : R) : p.val.1 = p.val.2 := by
    refine dg.induction (P := fun q => q.val.1 = q.val.2) ?_
      (isClosed_eq continuous_subtype_val.fst continuous_subtype_val.snd) p
    intro q hq
    obtain ⟨x, hx⟩ := him q.val.1 (fun n => (mem_iInter.mp hq n).1)
    obtain ⟨y, hy⟩ := him q.val.2 (fun n => (mem_iInter.mp hq n).2)
    have hxy : x = y := hi ((congrArg b hx).trans ((label q.property).trans (congrArg b hy.symm)))
    exact hx.symm.trans ((congrArg j hxy).trans hy)
  let z : CompleteErdosSpace := ⟨0, fun _ => Or.inl rfl⟩
  have hz : j z ∈ U := by
    change z ∈ j ⁻¹' U
    rw [he]
    change ‖(0 : ℓ²(ℕ, ℝ))‖ < 1
    simp
  obtain ⟨V, hv, hzv, hvu⟩ := normal_exists_closure_subset isClosed_singleton hu
    (singleton_subset_iff.mpr hz)
  have hx := hzv (mem_singleton (j z))
  apply escapes hn hv (subset_closure.trans hvu) hx
  intro y hy
  have hr : (j z, y) ∈ pairs U :=
    ⟨connectedComponentIn (closure V) (j z), compactComponent isClosed_closure (subset_closure hx),
      isConnected_connectedComponentIn_iff.mpr (subset_closure hx),
      (connectedComponentIn_subset _ _).trans hvu, mem_connectedComponentIn (subset_closure hx), hy⟩
  have e : j z = y := diag ⟨(j z, y), subset_closure hr⟩
  exact e ▸ hx

end Compact

-- 第二个投影在每个连通集上为常值，故相交子连续统在 P 中的包含关系可提升到图像闭包。
private theorem nestedProduct {P L : Type} [TopologicalSpace P] [TopologicalSpace L]
    [TotallyDisconnectedSpace L] (hp : IntersectingSubcontinuaNested P) (F : Set (P × L)) :
    IntersectingSubcontinuaNested F := by
  let p := fun x : F => x.val.1
  let b := fun x : F => x.val.2
  have cp : Continuous p := continuous_subtype_val.fst
  have cb : Continuous b := continuous_subtype_val.snd
  intro A B ha ca hb cc hab
  obtain ⟨x, hx, hy⟩ := hab
  have lift (S T : Set F) (cs : IsConnected S) (ct : IsConnected T)
      (xs : x ∈ S) (xt : x ∈ T) (h : p '' S ⊆ p '' T) : S ⊆ T := by
    intro y hys
    obtain ⟨z, hzt, hzy⟩ := h (mem_image_of_mem p hys)
    have bz : b z = b x := (ct.2.image b cb.continuousOn).subsingleton
      (mem_image_of_mem _ hzt) (mem_image_of_mem _ xt)
    have byx : b y = b x := (cs.2.image b cb.continuousOn).subsingleton
      (mem_image_of_mem _ hys) (mem_image_of_mem _ xs)
    have e : z = y := Subtype.ext (Prod.ext hzy (bz.trans byx.symm))
    exact e ▸ hzt
  exact (hp _ _ (ha.image cp) (ca.image p cp.continuousOn)
    (hb.image cp) (cc.image p cp.continuousOn)
    ⟨p x, mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩).imp
    (lift A B ca cc hx hy) (lift B A cc ca hy hx)

theorem noEmbedding {P : Type} [MetricSpace P] [CompactSpace P]
    (hp : IntersectingSubcontinuaNested P) {f : CompleteErdosSpace → P} (hf : IsEmbedding f) : False := by
  have : CompactSpace digits := isCompact_iff_compactSpace.mp digitsCompact
  have : TotallyDisconnectedSpace digits := digitsDisconnected
  let a := fun (x : CompleteErdosSpace) (i : ℕ) => (⟨x.val i, x.property i⟩ : digits)
  have ca : Continuous a := continuous_pi fun i =>
    ((evalCont i).comp continuous_subtype_val).subtype_mk _
  let g := fun x => (f x, a x)
  let F := closure (range g)
  have : CompactSpace F := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  let j : CompleteErdosSpace → F := fun x => ⟨g x, subset_closure (mem_range_self x)⟩
  have cj : Continuous j := (hf.continuous.prodMk ca).subtype_mk _
  have ej : IsEmbedding j := IsEmbedding.of_comp cj continuous_subtype_val.fst hf
  have dj : DenseRange j :=
    ((denseRange_inclusion_iff (subset_closure (s := range g))).mpr Subset.rfl).comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  apply obstruction (nestedProduct hp F) (j := j) ⟨ej.isInducing, dj⟩
    (b := fun x : F => x.val.2) continuous_subtype_val.snd
  intro x y h
  exact Subtype.ext (lp.ext (funext fun i => congrArg Subtype.val (congrFun (show a x = a y from h) i)))

end
end ErdosObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446647.main) := by
  rintro ⟨P, m, h⟩
  let : MetricSpace P := m
  obtain ⟨_, hc, _, _, hn, f, hf⟩ := h
  exact ErdosObstruction.noEmbedding hn hf
