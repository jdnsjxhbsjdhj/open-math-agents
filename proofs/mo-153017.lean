import OMAStatements.S_mo_153017

open CategoryTheory TopologicalSpace Opposite Filter Topology

namespace OMA.S_mo_153017

variable {R : Type} [CommRing R] {X Y : TopCat.{0}}

/-- The support as a subset of the whole space. -/
def bigSupp (F : TopCat.Presheaf (ModuleCat.{0} R) X) (U : Opens X) (s : F.obj (op U)) : Set X :=
  {x | ∃ hx : x ∈ U, F.germ U x hx s ≠ 0}

lemma supp_closed (F : TopCat.Presheaf (ModuleCat.{0} R) X) (U : Opens X) (s : F.obj (op U))
    {x : X} (hxU : x ∈ U) (hx : x ∉ bigSupp F U s) : ∀ᶠ y in 𝓝 x, y ∉ bigSupp F U s := by
  have h0 : F.germ U x hxU s = F.germ U x hxU 0 := by
    rw [map_zero]
    by_contra h
    exact hx ⟨hxU, h⟩
  obtain ⟨W, hxW, i₁, i₂, h⟩ := F.germ_eq x hxU hxU s 0 h0
  filter_upwards [W.isOpen.mem_nhds hxW] with y hy
  rintro ⟨hyU, hne⟩
  apply hne
  rw [← F.germ_res_apply i₁ y hy s, h, map_zero, map_zero]

/-- Ultrafilter form of the definition of proper supports. -/
lemma mem_shriek_iff (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (V : Opens Y)
    (s : F.obj (op ((Opens.map f).obj V))) :
    s ∈ shriek f F V ↔ ∀ 𝒰 : Ultrafilter X, bigSupp F ((Opens.map f).obj V) s ∈ 𝒰 →
      ∀ y ∈ V, Tendsto f 𝒰 (𝓝 y) →
        ∃ x ∈ bigSupp F ((Opens.map f).obj V) s, f x = y ∧ (𝒰 : Filter X) ≤ 𝓝 x := by
  have hcont : Continuous fun x : secSupp F ((Opens.map f).obj V) s =>
      (⟨f x.1.1, x.1.2⟩ : V) := by
    have : Continuous f := f.hom.continuous
    fun_prop
  let j : secSupp F ((Opens.map f).obj V) s → X := fun x => x.1.1
  have hj : IsInducing j := IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hjinj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hrange : Set.range j = bigSupp F ((Opens.map f).obj V) s := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y.1.2, y.2⟩
    · rintro ⟨hx, h⟩; exact ⟨⟨⟨x, hx⟩, h⟩, rfl⟩
  change IsProperMap _ ↔ _
  rw [isProperMap_iff_ultrafilter]
  constructor
  · rintro ⟨_, h⟩ 𝒰 h𝒰 y hy ht
    have h𝒰' : Set.range j ∈ 𝒰 := by rw [hrange]; exact h𝒰
    let 𝒱 : Ultrafilter (secSupp F ((Opens.map f).obj V) s) := 𝒰.comap hjinj h𝒰'
    have hmap : Filter.map j (𝒱 : Filter _) = 𝒰 := by
      rw [Ultrafilter.coe_comap]
      exact Filter.map_comap_of_mem h𝒰'
    have ht' : Tendsto (fun x : secSupp F ((Opens.map f).obj V) s =>
        (⟨f x.1.1, x.1.2⟩ : V)) 𝒱 (𝓝 (⟨y, hy⟩ : V)) := by
      rw [tendsto_subtype_rng]
      have : Tendsto (f ∘ j) 𝒱 (𝓝 y) := by
        rw [← tendsto_map'_iff, hmap]; exact ht
      exact this
    obtain ⟨x, hx, hle⟩ := h ht'
    refine ⟨j x, ⟨x.1.2, x.2⟩, congrArg Subtype.val hx, ?_⟩
    rw [← hmap]
    exact (Filter.map_mono hle).trans hj.continuous.continuousAt
  · intro h
    refine ⟨hcont, fun 𝒱 y ht => ?_⟩
    have h1 : bigSupp F ((Opens.map f).obj V) s ∈ 𝒱.map j := by
      rw [← hrange]
      exact Filter.range_mem_map
    have h2 : Tendsto f (𝒱.map j : Filter X) (𝓝 y.1) := by
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      exact (continuous_subtype_val.tendsto y).comp ht
    obtain ⟨x, ⟨hxU, hx⟩, hxy, hle⟩ := h _ h1 y.1 y.2 h2
    refine ⟨⟨⟨x, hxU⟩, hx⟩, Subtype.ext hxy, ?_⟩
    rw [hj.nhds_eq_comap, ← Filter.map_le_iff_le_comap]
    exact hle

/-- A section whose support is smaller also has proper support. -/
lemma mono_supp (f : X ⟶ Y) (F G : TopCat.Presheaf (ModuleCat.{0} R) X) (V : Opens Y)
    (s : F.obj (op ((Opens.map f).obj V))) (t : G.obj (op ((Opens.map f).obj V)))
    (hs : s ∈ shriek f F V) (h : bigSupp G _ t ⊆ bigSupp F _ s) : t ∈ shriek f G V := by
  rw [mem_shriek_iff] at *
  intro 𝒰 h𝒰 y hy ht
  obtain ⟨x, hx, hxy, hle⟩ := hs 𝒰 (Filter.mem_of_superset h𝒰 h) y hy ht
  refine ⟨x, ?_, hxy, hle⟩
  by_contra hcon
  have := hle (supp_closed G _ t hx.1 hcon)
  exact 𝒰.compl_notMem_iff.2 h𝒰 this

lemma res_supp (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) {V W : Opens Y} (h : W ≤ V)
    (s : F.obj (op ((Opens.map f).obj V))) (x : X) :
    x ∈ bigSupp F _ (res f F h s) ↔ x ∈ bigSupp F _ s ∧ f x ∈ W := by
  constructor
  · rintro ⟨hx, hne⟩
    refine ⟨⟨h hx, ?_⟩, hx⟩
    unfold res at hne
    rwa [F.germ_res_apply] at hne
  · rintro ⟨⟨hx, hne⟩, hW⟩
    refine ⟨hW, ?_⟩
    have e := F.germ_res_apply ((Opens.map f).map (homOfLE h)) x hW s
    exact fun h0 => hne (e.symm.trans h0)

lemma res_mem (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (V W : Opens Y) (h : W ≤ V)
    (s : F.obj (op ((Opens.map f).obj V))) (hs : s ∈ shriek f F V) :
    res f F h s ∈ shriek f F W := by
  rw [mem_shriek_iff] at *
  intro 𝒰 h𝒰 y hy ht
  obtain ⟨x, hx, hxy, hle⟩ := hs 𝒰 (Filter.mem_of_superset h𝒰
    fun x hx => ((res_supp f F h s x).1 hx).1) y (h hy) ht
  exact ⟨x, (res_supp f F h s x).2 ⟨hx, by rw [hxy]; exact hy⟩, hxy, hle⟩

lemma local_mem (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) {I : Type}
    (W : I → Opens Y) (s : F.obj (op ((Opens.map f).obj (iSup W))))
    (hs : ∀ i, res f F (le_iSup W i) s ∈ shriek f F (W i)) : s ∈ shriek f F (iSup W) := by
  rw [mem_shriek_iff]
  intro 𝒰 h𝒰 y hy ht
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
  have h1 := (mem_shriek_iff f F (W i) _).1 (hs i) 𝒰 (by
    filter_upwards [h𝒰, ht ((W i).isOpen.mem_nhds hi)] with x hx hx'
    exact (res_supp f F _ s x).2 ⟨hx, hx'⟩) y hi ht
  obtain ⟨x, hx, hxy, hle⟩ := h1
  exact ⟨x, ((res_supp f F _ s x).1 hx).1, hxy, hle⟩

lemma add_mem' (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (V : Opens Y)
    (s t : F.obj (op ((Opens.map f).obj V))) (hs : s ∈ shriek f F V) (ht : t ∈ shriek f F V) :
    s + t ∈ shriek f F V := by
  have hsub : bigSupp F _ (s + t) ⊆ bigSupp F _ s ∪ bigSupp F _ t := by
    rintro x ⟨hx, hne⟩
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    apply hne
    have h1 : F.germ _ x hx s = 0 := by
      by_contra h; exact hcon.1 ⟨hx, h⟩
    have h2 : F.germ _ x hx t = 0 := by
      by_contra h; exact hcon.2 ⟨hx, h⟩
    rw [map_add, h1, h2, add_zero]
  rw [mem_shriek_iff] at *
  intro 𝒰 h𝒰 y hy hT
  have key : ∃ x, f x = y ∧ (𝒰 : Filter X) ≤ 𝓝 x := by
    rcases Ultrafilter.union_mem_iff.1 (Filter.mem_of_superset h𝒰 hsub) with h | h
    · obtain ⟨x, _, h1, h2⟩ := hs 𝒰 h y hy hT
      exact ⟨x, h1, h2⟩
    · obtain ⟨x, _, h1, h2⟩ := ht 𝒰 h y hy hT
      exact ⟨x, h1, h2⟩
  obtain ⟨x, hxy, hle⟩ := key
  refine ⟨x, ?_, hxy, hle⟩
  by_contra hcon
  have hxU : x ∈ (Opens.map f).obj V := by change f x ∈ V; rw [hxy]; exact hy
  exact 𝒰.compl_notMem_iff.2 h𝒰 (hle (supp_closed F _ (s + t) hxU hcon))

lemma proper_all (f : X ⟶ Y) (F : TopCat.Presheaf (ModuleCat.{0} R) X) (hf : IsProperMap f)
    (V : Opens Y) : shriek f F V = Set.univ := by
  refine Set.eq_univ_of_forall fun s => ?_
  rw [mem_shriek_iff]
  intro 𝒰 h𝒰 y hy ht
  obtain ⟨x, hxy, hle⟩ := hf.ultrafilter_le_nhds_of_tendsto ht
  refine ⟨x, ?_, hxy, hle⟩
  by_contra hcon
  have hxU : x ∈ (Opens.map f).obj V := by change f x ∈ V; rw [hxy]; exact hy
  exact 𝒰.compl_notMem_iff.2 h𝒰 (hle (supp_closed F _ s hxU hcon))

lemma app_supp (F G : TopCat.Presheaf (ModuleCat.{0} R) X) (φ : F ⟶ G) (U : Opens X)
    (s : F.obj (op U)) : bigSupp G U (φ.app _ s) ⊆ bigSupp F U s := by
  rintro x ⟨hx, hne⟩
  refine ⟨hx, fun h => hne ?_⟩
  have := TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx φ s
  rw [← this, h]
  exact map_zero (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map φ))

end OMA.S_mo_153017

open OMA.S_mo_153017 in
theorem OMA.solution : type_of% @OMA.S_mo_153017.main := by
  intro R _ X Y f F
  refine ⟨?_, ⟨res_mem f F.1, ?_⟩, ?_, ?_, proper_all f F.1, ?_, ?_⟩
  · intro V
    refine ⟨{ carrier := shriek f F.1 V
              zero_mem' := ?_
              add_mem' := fun {a b} ha hb => add_mem' f F.1 V a b ha hb
              smul_mem' := ?_ }, rfl⟩
    · rw [mem_shriek_iff]
      intro 𝒰 h𝒰
      have : bigSupp F.1 ((Opens.map f).obj V) 0 = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx, hne⟩
        exact hne (map_zero _)
      rw [this] at h𝒰
      exact absurd h𝒰 𝒰.empty_notMem
    · intro c s hs
      refine mono_supp f F.1 F.1 V s _ hs ?_
      rintro x ⟨hx, hne⟩
      refine ⟨hx, fun h => hne ?_⟩
      rw [map_smul, h, smul_zero]
  · intro I W t ht hcompat
    have hcov : (Opens.map f).obj (iSup W) = ⨆ i, (Opens.map f).obj (W i) := by
      ext x; simp
    obtain ⟨s, hs, huniq⟩ := F.existsUnique_gluing' (fun i => (Opens.map f).obj (W i))
      ((Opens.map f).obj (iSup W)) (fun i => (Opens.map f).map (homOfLE (le_iSup W i)))
      hcov.le t (fun i j => hcompat i j)
    refine ⟨s, ⟨local_mem f F.1 W s fun i => ?_, hs⟩, fun s' hs' => huniq s' hs'.2⟩
    have : res f F.1 (le_iSup W i) s = t i := hs i
    rw [this]; exact ht i
  · intro G φ V s hs
    exact mono_supp f F.1 G.1 V s _ hs (app_supp F.1 G.1 φ _ s)
  · intro V s t hs h
    refine mono_supp f F.1 F.1 V s t hs ?_
    rintro x ⟨hx, hne⟩
    exact ⟨hx, h (a := ⟨x, hx⟩) hne⟩
  · intro hY s
    have : Subsingleton Y := ⟨fun a b => (hY.uniq a).trans (hY.uniq b).symm⟩
    rw [mem_shriek_iff, isCompact_iff_ultrafilter_le_nhds']
    have e : bigSupp F.1 ((Opens.map f).obj ⊤) s =
        {x : X | TopCat.Presheaf.germ F.1 ((Opens.map f).obj ⊤) x trivial s ≠ 0} := by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    rw [e]
    constructor
    · intro h 𝒰 h𝒰
      obtain ⟨x, hx, _, hle⟩ := h 𝒰 h𝒰 hY.default trivial (by
        refine tendsto_nhds.2 fun S _ hS => Filter.univ_mem' fun x => ?_
        change f x ∈ S
        rwa [Subsingleton.elim (f x) hY.default])
      exact ⟨x, hx, hle⟩
    · intro h 𝒰 h𝒰 y _ _
      obtain ⟨x, hx, hle⟩ := h 𝒰 h𝒰
      exact ⟨x, hx, Subsingleton.elim _ _, hle⟩
  · intro B K _ _ _ G V
    exact proper_all _ G.1 isProperMap_fst_of_compactSpace V
