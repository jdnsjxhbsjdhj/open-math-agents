import OMAStatements.S_mo_447105

/-!
Source: https://mathoverflow.net/questions/447105
Credit: @Kay0k1

Topological core of the second question: for a continuous closed surjective map f (as a proper bimeromorphic map is) and an open set U that is saturated and on which f is injective (the complement of the saturated exceptional locus), the image f(U) is open and f restricts to an open embedding of U, hence a homeomorphism onto an open subset. Caveat: purely topological; algebraicity of the complement Z, holomorphy of the inverse and the Moishezon compactification of the first question are not addressed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_447105.main := by
  intro X Y _ _ f hc hcl hsurj U hU hsat hinj
  have key : ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) := by
    intro V hVU hV
    have e : f '' V = (f '' Vᶜ)ᶜ := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩ ⟨x, hx, hxy⟩
        have hxU : x ∈ U := by
          rw [← hsat]
          exact ⟨v, hVU hv, hxy.symm⟩
        exact hx (hinj hxU (hVU hv) hxy ▸ hv)
      · intro hy
        obtain ⟨x, rfl⟩ := hsurj y
        by_contra hx
        exact hy ⟨x, fun hxV => hx ⟨x, hxV, rfl⟩, rfl⟩
    rw [e]
    exact (hcl _ hV.isClosed_compl).isOpen_compl
  refine ⟨key U le_rfl hU, ?_⟩
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact hc.comp continuous_subtype_val
  · intro a b hab
    exact Subtype.ext (hinj a.2 b.2 hab)
  · intro W hW
    have : (fun u : U => f u) '' W = f '' (Subtype.val '' W) := by
      rw [Set.image_image]
    rw [this]
    exact key _ (by rintro _ ⟨w, _, rfl⟩; exact w.2) (hU.isOpenMap_subtype_val W hW)
