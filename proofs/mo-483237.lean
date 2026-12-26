import OMAStatements.S_mo_483237

open OMA.S_mo_483237
open Set Function Topology

theorem OMA.solution : type_of% @OMA.S_mo_483237.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U Xbar Xtil _ _ _ j f hj hf hg
    obtain ⟨g, hgc, hright, hleft⟩ := hg
    let e : (f ⁻¹' range j) ≃ₜ range j :=
      { toFun := fun x => ⟨f x.1, x.2⟩
        invFun := g
        left_inv := hleft
        right_inv := fun y => Subtype.ext (hright y)
        continuous_toFun := (hf.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := hgc }
    let l : U → Xtil := fun x => (g ⟨j x, mem_range_self x⟩).1
    have hl₁ : f ∘ l = j := funext fun x => hright ⟨j x, mem_range_self x⟩
    have hl₂ : range l = f ⁻¹' range j := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        exact (g ⟨j a, mem_range_self a⟩).2
      · intro hx
        have hmem := hx
        change f x ∈ range j at hmem
        obtain ⟨a, ha⟩ := hmem
        refine ⟨a, ?_⟩
        change (g ⟨j a, mem_range_self a⟩).1 = x
        have he : (⟨j a, mem_range_self a⟩ : range j) = ⟨f x, hx⟩ :=
          Subtype.ext ha
        simpa only [he] using congrArg Subtype.val (hleft ⟨x, hx⟩)
    have unique (k : U → Xtil) (hk : f ∘ k = j) : k = l := by
      funext a
      have ha : f (k a) = j a := congrFun hk a
      have hm : f (k a) ∈ range j := ⟨a, ha.symm⟩
      have he : (⟨f (k a), hm⟩ : range j) = ⟨j a, mem_range_self a⟩ :=
        Subtype.ext ha
      exact (congrArg Subtype.val (hleft ⟨k a, hm⟩)).symm.trans
        (congrArg (fun y => (g y).1) he)
    refine ⟨⟨l, ⟨hl₁, hl₂⟩, fun k hk => unique k hk.1⟩, ?_⟩
    intro k hk _
    rw [unique k hk]
    have hopen : IsOpen (f ⁻¹' range j) := hj.isOpen_range.preimage hf
    have hsub : IsOpenEmbedding (Subtype.val : (f ⁻¹' range j) → Xtil) :=
      hopen.isOpenEmbedding_subtypeVal
    have hjr : IsOpenEmbedding (fun a : U => (⟨j a, mem_range_self a⟩ : range j)) := by
      exact IsOpenEmbedding.of_comp _ hj.isOpen_range.isOpenEmbedding_subtypeVal hj
    have hl : IsOpenEmbedding l := hsub.comp (e.symm.isOpenEmbedding.comp hjr)
    refine ⟨hl, hl.isOpen_range.isClosed_compl, ?_, ?_⟩
    · rw [hl₂]
      rfl
    · intro hd
      rw [interior_compl, hd.closure_eq]
      simp
  · intro Xbar Xtil _ _ f hc hf hs
    letI := hc
    exact Function.Surjective.compactSpace hf hs
  · intro X m D
    exact compl_iUnion D
  · intro X chi D1 D2 h hzero
    have hsplit := h (D1 ∪ D2) (D1 ∪ D2)ᶜ
    rw [union_compl_self, inter_compl_self, hzero] at hsplit
    linarith [h D1 D2]
