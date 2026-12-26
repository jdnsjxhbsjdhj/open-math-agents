import OMAStatements.S_mo_418169
import Mathlib

theorem OMA_Helpers.snd_lh (G X : Type) [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace X] : IsLocalHomeomorph (fun a : G × X => a.2) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  rintro ⟨g, x⟩
  have ho : IsOpen (({g} : Set G) ×ˢ (Set.univ : Set X)) := (isOpen_discrete _).prod isOpen_univ
  refine ⟨_, ho.mem_nhds (by simp), ?_⟩
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_snd.comp continuous_subtype_val) ?_ (isOpenMap_snd.comp ho.isOpenMap_subtype_val)
  rintro ⟨⟨a, b⟩, h1⟩ ⟨⟨c, d⟩, h2⟩ h
  have h3 : a = g := h1.1
  have h4 : c = g := h2.1
  have h5 : b = d := h
  subst h3 h4 h5
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_418169.main := by
  refine ⟨?_, ?_⟩
  · intro G X _ _ _ _ _ _ _ _
    have hc : Continuous (fun a : G × X => a.1 • a.2) :=
      continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g
    have hc' : Continuous (fun a : G × X => a.1⁻¹ • a.2) :=
      continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⁻¹
    let e : G × X ≃ₜ G × X :=
      { toFun := fun a => (a.1, a.1 • a.2)
        invFun := fun a => (a.1, a.1⁻¹ • a.2)
        left_inv := fun a => by simp
        right_inv := fun a => by simp
        continuous_toFun := continuous_fst.prodMk hc
        continuous_invFun := continuous_fst.prodMk hc' }
    refine ⟨OMA_Helpers.snd_lh G X, (OMA_Helpers.snd_lh G X).comp e.isLocalHomeomorph, ?_, ?_, ?_⟩
    · exact isProperMap_of_comp_of_t2 (continuous_snd.prodMk hc) continuous_fst
        (isProperMap_snd_of_compactSpace (X := G) (Y := X))
    · intro z
      refine Set.Finite.of_finite_image (f := Prod.fst) (Set.toFinite _) ?_
      rintro ⟨a, b⟩ h1 ⟨c, d⟩ h2 h
      have h3 : b = z.1 := congrArg Prod.fst h1
      have h4 : d = z.1 := congrArg Prod.fst h2
      exact Prod.ext h (h3.trans h4.symm)
    · intro x
      infer_instance
  · intro R X _ _ s t hs hp x y
    have hK : IsCompact {r : R | s r = x ∧ t r = y} := by
      have := hp.isCompact_preimage (isCompact_singleton (x := (x, y)))
      convert this using 1
      ext r
      simp
    have hU : ∀ r : R, ∃ U ∈ nhds r, Set.InjOn s U := by
      intro r
      obtain ⟨U, hU, h⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hs r
      exact ⟨U, hU, Set.injOn_iff_injective.2 h.injective⟩
    choose U hU hinj using hU
    obtain ⟨F, hF, hcov⟩ := hK.elim_nhds_subcover U fun r _ => hU r
    refine F.finite_toSet.subset fun r hr => ?_
    obtain ⟨q, hq, hrq⟩ := Set.mem_iUnion₂.1 (hcov hr)
    have : r = q := hinj q hrq (mem_of_mem_nhds (hU q)) (hr.1.trans (hF q hq).1.symm)
    exact this ▸ hq
