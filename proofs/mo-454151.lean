import OMAStatements.S_mo_454151

open OMA.S_mo_454151
open Topology

lemma crit {W Y : Type*} [TopologicalSpace W] [TopologicalSpace Y] (g : W → OnePoint Y)
    (h1 : ∀ V : Set Y, IsOpen V → IsOpen (g ⁻¹' ((↑) '' V)))
    (h2 : ∀ C : Set Y, IsClosed C → IsCompact C → IsClosed (g ⁻¹' ((↑) '' C))) :
    Continuous g := by
  rw [continuous_def]
  intro U hU
  by_cases h : OnePoint.infty ∈ U
  · obtain ⟨hc, hk⟩ := (OnePoint.isOpen_iff_of_mem h).1 hU
    have h3 := h2 _ hc hk
    have h4 : ((↑) '' ((↑) ⁻¹' U : Set Y)ᶜ : Set (OnePoint Y)) = Uᶜ := by
      ext z
      induction z using OnePoint.rec with
      | infty => simp [h]
      | coe z => simp
    rw [h4, Set.preimage_compl, isClosed_compl_iff] at h3
    exact h3
  · have h3 := h1 _ ((OnePoint.isOpen_iff_of_notMem h).1 hU)
    have h4 : ((↑) '' ((↑) ⁻¹' U : Set Y) : Set (OnePoint Y)) = U := by
      ext z
      induction z using OnePoint.rec with
      | infty => simp [h]
      | coe z => simp
    rwa [h4] at h3

lemma closed_coe {Y : Type*} [TopologicalSpace Y] [T2Space Y] {C : Set Y} (hC : IsCompact C) :
    IsClosed ((↑) '' C : Set (OnePoint Y)) :=
  OnePoint.isClosed_image_coe.2 ⟨hC.isClosed, hC⟩

/-- Slices: a compact parameter can be moved inside the compactification. -/
def slide {T Z : Type*} (p : T × OnePoint Z) : OnePoint (T × Z) :=
  p.2.elim OnePoint.infty (fun z => ((p.1, z) : T × Z))

lemma slide_cont {T Z : Type*} [TopologicalSpace T] [TopologicalSpace Z] [T2Space Z] :
    Continuous (slide : T × OnePoint Z → OnePoint (T × Z)) := by
  have hpre : ∀ V : Set (T × Z), slide ⁻¹' ((↑) '' V) =
      (Prod.map id (↑) : T × Z → T × OnePoint Z) '' V := by
    intro V
    ext ⟨t, z⟩
    induction z using OnePoint.rec with
    | infty => simp [slide]
    | coe z => simp [slide]
  have hop : IsOpenMap (Prod.map id (↑) : T × Z → T × OnePoint Z) :=
    IsOpenMap.id.prodMap OnePoint.isOpenMap_coe
  apply crit
  · intro V hV
    rw [hpre]; exact hop _ hV
  · intro C hC hK
    rw [hpre, ← isOpen_compl_iff]
    have : ((Prod.map id (↑) : T × Z → T × OnePoint Z) '' C)ᶜ =
        (Prod.map id (↑) : T × Z → T × OnePoint Z) '' Cᶜ ∪
          Prod.snd ⁻¹' ((↑) '' (Prod.snd '' C) : Set (OnePoint Z))ᶜ := by
      ext ⟨t, z⟩
      induction z using OnePoint.rec with
      | infty => simp
      | coe z =>
        simp only [Set.mem_compl_iff, Set.mem_image, Prod.map, Prod.exists, id, Prod.mk.injEq,
          OnePoint.coe_eq_coe, Set.mem_union, Set.mem_preimage]
        constructor
        · intro h; left; exact ⟨t, z, fun h' => h ⟨t, z, h', rfl, rfl⟩, rfl, rfl⟩
        · rintro (⟨a, b, h, rfl, rfl⟩ | h)
          · rintro ⟨a', b', h', rfl, rfl⟩; exact h h'
          · rintro ⟨a', b', h', rfl, rfl⟩; exact h ⟨b', ⟨a', b', h', rfl⟩, rfl⟩
    rw [this]
    exact (hop _ hC.isOpen_compl).union
      ((closed_coe (hK.image continuous_snd)).isOpen_compl.preimage continuous_snd)

lemma smash_cont {L K : Type} [TopologicalSpace L] [TopologicalSpace K] [T2Space L] [T2Space K] :
    Continuous (fun p : OnePoint L × OnePoint K => smash p.1 p.2) := by
  have hpre : ∀ V : Set (L × K), (fun p : OnePoint L × OnePoint K => smash p.1 p.2) ⁻¹' ((↑) '' V) =
      (Prod.map (↑) (↑) : L × K → OnePoint L × OnePoint K) '' V := by
    intro V
    ext ⟨a, b⟩
    induction a using OnePoint.rec with
    | infty => simp [smash]
    | coe a =>
      induction b using OnePoint.rec with
      | infty => simp [smash]
      | coe b => simp [smash]
  have hop : IsOpenMap (Prod.map (↑) (↑) : L × K → OnePoint L × OnePoint K) :=
    OnePoint.isOpenMap_coe.prodMap OnePoint.isOpenMap_coe
  apply crit
  · intro V hV
    rw [hpre]; exact hop _ hV
  · intro C hC hK
    rw [hpre, ← isOpen_compl_iff]
    have : ((Prod.map (↑) (↑) : L × K → OnePoint L × OnePoint K) '' C)ᶜ =
        (Prod.map (↑) (↑) : L × K → OnePoint L × OnePoint K) '' Cᶜ ∪
          (Prod.fst ⁻¹' ((↑) '' (Prod.fst '' C) : Set (OnePoint L))ᶜ ∪
          Prod.snd ⁻¹' ((↑) '' (Prod.snd '' C) : Set (OnePoint K))ᶜ) := by
      ext ⟨a, b⟩
      induction a using OnePoint.rec with
      | infty => simp
      | coe a =>
        induction b using OnePoint.rec with
        | infty => simp
        | coe b =>
          simp only [Set.mem_compl_iff, Set.mem_image, Prod.map, Prod.exists, Prod.mk.injEq,
            OnePoint.coe_eq_coe, Set.mem_union, Set.mem_preimage]
          constructor
          · intro h; left; exact ⟨a, b, fun h' => h ⟨a, b, h', rfl, rfl⟩, rfl, rfl⟩
          · rintro (⟨a', b', h, rfl, rfl⟩ | h | h)
            · rintro ⟨a', b', h', rfl, rfl⟩; exact h h'
            · rintro ⟨a', b', h', rfl, rfl⟩; exact h ⟨a', ⟨a', b', h', rfl⟩, rfl⟩
            · rintro ⟨a', b', h', rfl, rfl⟩; exact h ⟨b', ⟨a', b', h', rfl⟩, rfl⟩
    rw [this]
    exact (hop _ hC.isOpen_compl).union
      (((closed_coe (hK.image continuous_fst)).isOpen_compl.preimage continuous_fst).union
      ((closed_coe (hK.image continuous_snd)).isOpen_compl.preimage continuous_snd))

/-- The map on compactifications induced by x. -/
def pm {X L K : Type} (x : X → OnePoint L) (z : OnePoint (X × K)) : OnePoint (L × K) :=
  z.elim OnePoint.infty (fun p => smash (x p.1) (p.2 : OnePoint K))

lemma pm_cont {X L K : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace L] [TopologicalSpace K] [T2Space L] [T2Space K]
    (x : X → OnePoint L) (hx : Continuous x) : Continuous (pm x : OnePoint (X × K) → _) := by
  have hg : Continuous (fun p : X × K => smash (x p.1) (p.2 : OnePoint K)) :=
    smash_cont.comp ((hx.comp continuous_fst).prodMk (OnePoint.continuous_coe.comp continuous_snd))
  have hpre : ∀ V : Set (L × K), (pm x : OnePoint (X × K) → _) ⁻¹' ((↑) '' V) =
      (↑) '' ((fun p : X × K => smash (x p.1) (p.2 : OnePoint K)) ⁻¹' ((↑) '' V)) := by
    intro V
    ext z
    induction z using OnePoint.rec with
    | infty => simp [pm]
    | coe z => simp [pm]
  apply crit
  · intro V hV
    rw [hpre]
    exact OnePoint.isOpenMap_coe _ ((OnePoint.isOpenMap_coe _ hV).preimage hg)
  · intro C hC hK
    rw [hpre]
    apply closed_coe
    refine IsCompact.of_isClosed_subset (isCompact_univ.prod (hK.image continuous_snd))
      ((closed_coe hK).preimage hg) ?_
    rintro ⟨y, k⟩ ⟨⟨l, k'⟩, h1, h2⟩
    refine ⟨trivial, ⟨(l, k'), h1, ?_⟩⟩
    dsimp only at h2 ⊢
    generalize x y = w at h2
    induction w using OnePoint.rec with
    | infty => simp [smash] at h2
    | coe w => simp [smash] at h2; exact h2.2

lemma smash_zero {L K : Type} [Zero L] [Zero K] (w : OnePoint L) (k : K) :
    smash w (k : OnePoint K) = ((0, 0) : L × K) ↔ w = (0 : L) ∧ k = 0 := by
  induction w using OnePoint.rec with
  | infty => simp [smash]
  | coe w => simp [smash]

lemma pairing_zero {S X L K : Type} [Zero L] [Zero K] (x : X → OnePoint L)
    (a : S → OnePoint (X × K)) (s : S) :
    pairing x a s = ((0, 0) : L × K) ↔ ∃ y : X, a s = ((y, 0) : X × K) ∧ x y = (0 : L) := by
  unfold pairing
  generalize a s = w
  induction w using OnePoint.rec with
  | infty => simp
  | coe w =>
    obtain ⟨y, k⟩ := w
    simp only [OnePoint.elim_some, smash_zero, OnePoint.coe_eq_coe, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨y, ⟨rfl, h2⟩, h1⟩
    · rintro ⟨y', ⟨rfl, h2⟩, h1⟩; exact ⟨h1, h2⟩

theorem OMA.solution : type_of% @OMA.S_mo_454151.main := by
  refine ⟨?_, ?_⟩
  · intro S X L K _ _ _ _ _ _ _ _ _ _
    have hc : ∀ (x : C(X, OnePoint L)) (a : C(S, OnePoint (X × K))), Continuous (pairing x a) :=
      fun x a => (pm_cont x x.continuous).comp a.continuous
    refine ⟨hc, ?_, ?_⟩
    · rintro x x' a a' c c' h h' ⟨H⟩ ⟨J⟩
      -- the family of maps over the interval
      let g : unitInterval × S → OnePoint (L × K) := fun p =>
        (slide ((p.1, J p) : unitInterval × OnePoint (X × K))).elim OnePoint.infty
          (fun q => smash (H (q.1, q.2.1)) (q.2.2 : OnePoint K))
      have hg : Continuous g := by
        let r : OnePoint (unitInterval × (X × K)) → OnePoint ((unitInterval × X) × K) :=
          OnePoint.map (Homeomorph.prodAssoc unitInterval X K).symm
        have hr : Continuous r := (Homeomorph.prodAssoc unitInterval X K).symm.onePointCongr.continuous
        have e : g = fun p => pm (K := K) H (r (slide (p.1, J p))) := by
          funext p
          simp only [g]
          generalize slide (p.1, J p) = w
          induction w using OnePoint.rec with
          | infty => rfl
          | coe w => rfl
        rw [e]
        exact (pm_cont H H.continuous).comp (hr.comp (slide_cont.comp
          (continuous_fst.prodMk J.continuous)))
      refine ⟨⟨⟨g, hg⟩, ?_, ?_⟩⟩
      · intro s
        rw [h]
        change g (0, s) = _
        simp only [g, J.apply_zero, pairing]
        generalize a s = w
        induction w using OnePoint.rec with
        | infty => rfl
        | coe w => simp [slide]
      · intro s
        rw [h']
        change g (1, s) = _
        simp only [g, J.apply_one, pairing]
        generalize a' s = w
        induction w using OnePoint.rec with
        | infty => rfl
        | coe w => simp [slide]
    · intro x a
      choose f hf using fun s : Mfd a => s.2
      have hfc : Continuous f := by
        have h1 : Continuous (fun s : Mfd a => ((f s, 0) : X × K)) := by
          rw [OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff]
          have : ((↑) : X × K → OnePoint (X × K)) ∘ (fun s : Mfd a => ((f s, 0) : X × K)) =
              fun s => a s.1 := by
            funext s; exact (hf s).symm
          rw [this]
          exact a.continuous.comp continuous_subtype_val
        exact continuous_fst.comp h1
      refine ⟨⟨f, hfc⟩, hf, ?_⟩
      have key : ∀ s : Mfd a, ∀ y : X, a s.1 = ((y, 0) : X × K) → f s = y := by
        intro s y h
        rw [hf s, OnePoint.coe_eq_coe] at h
        exact congrArg Prod.fst h
      have hM : ∀ s, pairing x a s = ((0, 0) : L × K) → ∃ y : X, a s = ((y, 0) : X × K) :=
        fun s hs => ((pairing_zero x a s).1 hs).imp fun _ h => h.1
      have hN : ∀ s (hs : pairing x a s = ((0, 0) : L × K)), x (f ⟨s, hM s hs⟩) = (0 : L) := by
        intro s hs
        obtain ⟨y, h1, h2⟩ := (pairing_zero x a s).1 hs
        rw [key ⟨s, hM s hs⟩ y h1, h2]
      refine ⟨{ toFun := fun s => ⟨(⟨s.1, hM s.1 s.2⟩, ⟨f ⟨s.1, hM s.1 s.2⟩, hN s.1 s.2⟩), rfl⟩
                invFun := fun p => ⟨p.1.1.1, (pairing_zero x a _).2
                  ⟨f p.1.1, hf _, by have := p.2; dsimp at this; rw [this]; exact p.1.2.2⟩⟩
                left_inv := fun s => rfl
                right_inv := fun p => ?_
                continuous_toFun := ?_
                continuous_invFun := ?_ }, fun s => rfl⟩
      · apply Subtype.ext
        refine Prod.ext rfl (Subtype.ext ?_)
        exact p.2
      · have h1 : Continuous (fun s : {s : S // pairing x a s = ((0, 0) : L × K)} =>
            (⟨s.1, hM s.1 s.2⟩ : Mfd a)) := continuous_subtype_val.subtype_mk _
        exact (h1.prodMk ((hfc.comp h1).subtype_mk _)).subtype_mk _
      · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  · intro E X L K _ _ _ _ _ _ _ _ _ _ _ _ v f s e v' f' s' hv hf hs sv ss
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    have : CompleteSpace (L × K) := FiniteDimensional.complete ℝ (L × K)
    let D : E →L[ℝ] L × K := (s'.comp f').prod v'
    have hD : HasStrictFDerivAt (fun z => (s (f z), v z)) D e := (hs.comp e hf).prodMk hv
    refine ⟨D, hD, ?_, ?_, ?_⟩
    · intro z
      simp only [D, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, Prod.mk_eq_zero]
      exact and_comm
    · constructor
      · intro h
        rw [eq_top_iff]
        intro y _
        obtain ⟨z, hz⟩ := h (s' y, 0)
        have h1 : s' (f' z) = s' y := congrArg Prod.fst hz
        have h2 : v' z = 0 := congrArg Prod.snd hz
        refine Submodule.mem_sup.2 ⟨f' z, ⟨z, h2, rfl⟩, y - f' z, ?_, by abel⟩
        change s' (y - f' z) = 0
        rw [map_sub, h1, sub_self]
      · rintro h ⟨l, k⟩
        obtain ⟨z, rfl⟩ := sv k
        obtain ⟨y, hy⟩ := ss (l - s' (f' z))
        have hy' : y ∈ v'.ker.map (f' : E →ₗ[ℝ] X) ⊔ s'.ker := by rw [h]; trivial
        obtain ⟨_, ⟨w, hw, rfl⟩, n, hn, hyn⟩ := Submodule.mem_sup.1 hy'
        have hw' : v' w = 0 := hw
        have hn' : s' n = 0 := hn
        have h3 : s' (f' w) = l - s' (f' z) := by
          rw [← hy, ← hyn, map_add, hn', add_zero]; rfl
        refine ⟨z + w, Prod.ext ?_ ?_⟩
        · change s' (f' (z + w)) = l
          rw [map_add, map_add, h3]; abel
        · change v' (z + w) = v' z
          rw [map_add, hw', add_zero]
    · intro h
      have hr : D.range = ⊤ := LinearMap.range_eq_top.2 h
      refine ⟨?_, ⟨(D : E →ₗ[ℝ] L × K).quotKerEquivOfSurjective h, fun z => rfl⟩,
        hD.implicitToOpenPartialHomeomorph _ _ hr,
        hD.mem_implicitToOpenPartialHomeomorph_source hr,
        fun z => hD.implicitToOpenPartialHomeomorph_fst hr z⟩
      have h1 := LinearMap.finrank_range_add_finrank_ker (D : E →ₗ[ℝ] L × K)
      rw [LinearMap.range_eq_top.2 h, finrank_top, Module.finrank_prod] at h1
      rw [← h1]; exact add_comm _ _
