import OMAStatements.S_mo_404111
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404111.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ _ f hf y h
    have hcl : IsClosedMap f := hf.isClosedMap
    have hK : IsCompact (f ⁻¹' {y}) := hf.isCompact_preimage isCompact_singleton
    refine ⟨?_, ?_⟩
    · obtain ⟨W, U, -, -, -, -, hUr, -, hyU, -, -⟩ := h Set.univ Filter.univ_mem
      have hr : IsClosed (Set.range f) := hcl.isClosed_range
      obtain ⟨x, hx⟩ := closure_minimal hUr hr hyU
      exact ⟨x, hx⟩
    · rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK.isClosed]
      intro u v hu hv huv hd
      by_contra hcon
      rw [not_or, Set.not_subset, Set.not_subset] at hcon
      obtain ⟨⟨b, hbF, hbu⟩, ⟨a, haF, hav⟩⟩ := hcon
      have hau : a ∈ u := (huv haF).resolve_right hav
      have hbv : b ∈ v := (huv hbF).resolve_left hbu
      obtain ⟨P, Q, hP, hQ, huP, hvQ, hPQ⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK.inter_right hu) (hK.inter_right hv)
          (hd.mono Set.inter_subset_right Set.inter_subset_right)
      have hVo : IsOpen (f '' (P ∪ Q)ᶜ)ᶜ :=
        (hcl _ (hP.union hQ).isClosed_compl).isOpen_compl
      have hyV : y ∈ (f '' (P ∪ Q)ᶜ)ᶜ := by
        rintro ⟨x, hx, hxy⟩
        apply hx
        rcases huv (show x ∈ f ⁻¹' {y} from hxy) with h1 | h1
        · exact Or.inl (huP ⟨hxy, h1⟩)
        · exact Or.inr (hvQ ⟨hxy, h1⟩)
      obtain ⟨W, U, -, hyW, hWV, hUW, hUr, hUc, -, hinj, hdense⟩ := h _ (hVo.mem_nhds hyV)
      have hpre : IsPreconnected (f ⁻¹' U) := by
        have : PreconnectedSpace U := Subtype.preconnectedSpace hUc
        have h1 : IsPreconnected ((U.restrictPreimage f) ⁻¹' Set.univ) := by
          refine isPreconnected_univ.preimage_of_isClosedMap ?_ (hcl.restrictPreimage U) ?_
          · intro p q hpq
            exact Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val hpq))
          · rintro ⟨z, hz⟩ -
            obtain ⟨x, rfl⟩ := hUr hz
            exact ⟨⟨x, hz⟩, rfl⟩
        exact isPreconnected_iff_preconnectedSpace.mpr ⟨h1⟩
      have hsub : f ⁻¹' U ⊆ P ∪ Q := by
        intro x hx
        by_contra hn
        exact hWV (hUW hx) ⟨x, hn, rfl⟩
      have haW : a ∈ f ⁻¹' W := by
        have : f a = y := haF
        simpa [this] using hyW
      have hbW : b ∈ f ⁻¹' W := by
        have : f b = y := hbF
        simpa [this] using hyW
      rcases hpre.subset_or_subset hP hQ hPQ hsub with h1 | h1
      · obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp (hdense hbW) Q hQ (hvQ ⟨hbF, hbv⟩)
        exact Set.disjoint_left.mp hPQ (h1 hx') hx
      · obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp (hdense haW) P hP (huP ⟨haF, hau⟩)
        exact Set.disjoint_left.mp hPQ hx (h1 hx')
  · intro A K _ _ _ _ _ _ b hb
    exact IsIntegrallyClosed.isIntegral_iff.mp hb
