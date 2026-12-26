import OMAStatements.S_mo_177114
import Mathlib

open Topology
theorem OMA.solution : type_of% @OMA.S_mo_177114.main := by
  intro ι X _ _ d K hK hfin hsep
  classical
  let B : ∀ i j, Set (X i × X j) := fun i j =>
    closure (OMA.S_mo_177114.graph d i j) ∩ (Prod.fst ⁻¹' (d.e i j).source)ᶜ
  have hBc : ∀ i j, IsClosed (B i j) := fun i j =>
    isClosed_closure.inter ((d.e i j).open_source.preimage continuous_fst).isClosed_compl
  have hcl : ∀ i j p, p ∈ closure (OMA.S_mo_177114.graph d i j) → p.1 ∈ (d.e i j).source →
      p ∈ OMA.S_mo_177114.graph d i j := by
    intro i j p hp hs
    refine ⟨hs, ?_⟩
    by_contra hne
    have hc : ContinuousAt (fun q : X i × X j => (d.e i j q.1, q.2)) p :=
      (((d.e i j).continuousAt hs).comp continuousAt_fst).prodMk continuousAt_snd
    obtain ⟨A, C, hA, hC, h1, h2, hAC⟩ := t2_separation hne
    have hn : (fun q : X i × X j => (d.e i j q.1, q.2)) ⁻¹' (A ×ˢ C) ∈ 𝓝 p :=
      hc.preimage_mem_nhds (prod_mem_nhds (hA.mem_nhds h1) (hC.mem_nhds h2))
    obtain ⟨q, hq, hqg⟩ := mem_closure_iff_nhds.1 hp _ hn
    have : d.e i j q.1 ∈ C := by
      rw [hqg.2]; exact hq.2
    exact Set.disjoint_left.1 hAC hq.1 this
  have htube : ∀ i j, ∃ U : Set (X i), ∃ V : Set (X j), IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ K j ⊆ V ∧
      U ×ˢ V ⊆ (B i j)ᶜ := by
    intro i j
    apply generalized_tube_lemma (hK i) (hK j) (hBc i j).isOpen_compl
    rintro p ⟨h1, h2⟩ hp
    exact hp.2 (hsep i j p hp.1 h1 h2).1
  choose U V hU hV hKU hKV hUV using htube
  let W : ∀ i, Set (X i) := fun i => ⋂ j ∈ (hfin i).toFinset, U i j ∩ V j i
  have hWo : ∀ i, IsOpen (W i) := fun i =>
    isOpen_biInter_finset fun j _ => (hU i j).inter (hV j i)
  have hKW : ∀ i, K i ⊆ W i := fun i =>
    Set.subset_iInter₂ fun j _ => Set.subset_inter (hKU i j) (hKV j i)
  let s : Setoid (Σ i, W i) := ⟨OMA.S_mo_177114.rel d W, by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact d.refl _ _
    · intro a b h
      have := d.symm _ _ _ h.1
      rw [h.2] at this
      exact this
    · intro a b c h h'
      have := d.trans a.1 b.1 c.1 _ h.1 (by rw [h.2]; exact h'.1)
      refine ⟨this.1, ?_⟩
      rw [this.2, h.2]
      exact h'.2⟩
  have hopen : IsOpenMap (Quotient.mk s) := by
    intro O hO
    rw [← (isQuotientMap_quotient_mk' (s := s)).isOpen_preimage]
    rw [isOpen_sigma_iff]
    intro j
    have : Sigma.mk j ⁻¹' (Quotient.mk' (s := s) ⁻¹' (Quotient.mk s '' O)) =
        ⋃ i, (Subtype.val : W j → X j) ⁻¹' ((d.e j i).source ∩ d.e j i ⁻¹' ((Subtype.val : W i → X i) '' ((Sigma.mk (β := fun k => ↥(W k)) i) ⁻¹' O))) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨i, x⟩, hx, h⟩
        have h' := s.symm (Quotient.exact h)
        exact ⟨i, h'.1, x, hx, h'.2.symm⟩
      · rintro ⟨i, hs, x, hx, h⟩
        refine ⟨⟨i, x⟩, hx, Quotient.sound (s.symm ?_)⟩
        exact ⟨hs, h.symm⟩
    rw [this]
    refine isOpen_iUnion fun i => ?_
    exact ((d.e j i).isOpen_inter_preimage
      ((hWo i).isOpenMap_subtype_val _ (hO.preimage continuous_sigmaMk))).preimage continuous_subtype_val
  refine ⟨W, s, fun i => ⟨hWo i, hKW i⟩, fun a b => Iff.rfl, ?_, ?_⟩
  · have hq : IsOpenQuotientMap (Quotient.mk s) :=
      ⟨Quotient.mk_surjective, continuous_quotient_mk', hopen⟩
    rw [t2Space_iff_of_isOpenQuotientMap hq, ← isOpen_compl_iff, isOpen_prod_iff]
    rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    have hng : ((x : X i), (y : X j)) ∉ OMA.S_mo_177114.graph d i j := fun h =>
      hxy (Quotient.sound (show s.r ⟨i, x⟩ ⟨j, y⟩ from h))
    have hnc : ((x : X i), (y : X j)) ∉ closure (OMA.S_mo_177114.graph d i j) := by
      intro hc
      by_cases hne : (d.e i j).source.Nonempty
      · have hne' : (d.e j i).source.Nonempty := by
          obtain ⟨z, hz⟩ := hne
          exact ⟨_, (d.symm i j z hz).1⟩
        have hx := Set.mem_iInter₂.1 x.2 j ((hfin i).mem_toFinset.2 hne)
        have hy := Set.mem_iInter₂.1 y.2 i ((hfin j).mem_toFinset.2 hne')
        have := hUV i j (Set.mk_mem_prod hx.1 hy.2)
        exact this ⟨hc, fun hs => hng (hcl i j _ hc hs)⟩
      · have : OMA.S_mo_177114.graph d i j = ∅ :=
          Set.eq_empty_of_forall_notMem fun p hp => hne ⟨_, hp.1⟩
        rw [this, closure_empty] at hc
        exact hc
    obtain ⟨A, C, hA, hC, h1, h2, hAC⟩ :=
      isOpen_prod_iff.1 (isClosed_closure (s := OMA.S_mo_177114.graph d i j)).isOpen_compl _ _ hnc
    refine ⟨Sigma.mk i '' (Subtype.val ⁻¹' A), Sigma.mk j '' (Subtype.val ⁻¹' C),
      isOpenMap_sigmaMk _ (hA.preimage continuous_subtype_val),
      isOpenMap_sigmaMk _ (hC.preimage continuous_subtype_val),
      ⟨x, h1, rfl⟩, ⟨y, h2, rfl⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨⟨x', hx', rfl⟩, ⟨y', hy', rfl⟩⟩ h
    exact hAC (Set.mk_mem_prod hx' hy') (subset_closure (Quotient.exact h))
  · intro i
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_quotient_mk'.comp continuous_sigmaMk) ?_ (hopen.comp isOpenMap_sigmaMk)
    intro x y h
    have h' : OMA.S_mo_177114.rel d W ⟨i, x⟩ ⟨i, y⟩ := Quotient.exact h
    apply Subtype.ext
    exact (d.refl i x).2.symm.trans h'.2
