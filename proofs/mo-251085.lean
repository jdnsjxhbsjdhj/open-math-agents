import OMAStatements.S_mo_251085

open OMA.S_mo_251085

theorem OMA.solution : type_of% @OMA.S_mo_251085.main := by
  intro V _ N K K' σ τ v hN hK hNK hNK' hflip hv hvτ
  obtain ⟨hσne, hd, hσK, hτK, hlk, hK'eq⟩ := hflip
  have mK' : ∀ ρ : Finset V, ρ ∈ K' ↔
      ((ρ ∈ K ∧ ¬ σ ⊆ ρ) ∨ ∃ α β : Finset V, α ⊂ σ ∧ β ⊆ τ ∧ ρ = α ∪ β) := by
    intro ρ
    rw [hK'eq]
    exact Iff.rfl
  -- first clause
  have lemA : ∀ ρ : Finset V, (ρ ∈ K' ∧ ¬ τ ⊆ ρ) ↔ (ρ ∈ K ∧ ¬ σ ⊆ ρ) := by
    intro ρ
    rw [mK']
    constructor
    · rintro ⟨h | ⟨α, β, hα, hβ, rfl⟩, hτρ⟩
      · exact h
      · obtain ⟨hαs, hαn⟩ := Finset.ssubset_iff_subset_ne.mp hα
        have hβ' : β ⊂ τ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hβ, ?_⟩
          rintro rfl
          exact hτρ Finset.subset_union_right
        have h1 := ((hlk β).mpr hβ').2
        refine ⟨hK _ h1 _ ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact Finset.mem_union_right _ (hαs h)
          · exact Finset.mem_union_left _ h
        · intro hσ
          apply hαn
          refine Finset.Subset.antisymm hαs ?_
          intro x hx
          rcases Finset.mem_union.mp (hσ hx) with h | h
          · exact h
          · exact absurd (hβ h) (Finset.disjoint_left.mp hd hx)
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inl ⟨h1, h2⟩, fun h => hτK (hK _ h1 _ h)⟩
  -- second clause
  have lemB : ∀ ρ : Finset V, (ρ ∈ K' ∧ ¬ τ ⊆ ρ ∧ ρ ∪ τ ∈ K') ↔
      (ρ ∈ K ∧ ¬ σ ⊆ ρ ∧ ρ ∪ σ ∈ K) := by
    intro ρ
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨hρK, hσρ⟩ := (lemA ρ).mp ⟨h1, h2⟩
      refine ⟨hρK, hσρ, ?_⟩
      rcases (mK' _).mp h3 with ⟨h, _⟩ | ⟨α, β, hα, hβ, he⟩
      · exact absurd (hK _ h _ Finset.subset_union_right) hτK
      · obtain ⟨hαs, hαn⟩ := Finset.ssubset_iff_subset_ne.mp hα
        have hβ' : ρ ∩ τ ⊂ τ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
          intro e
          apply h2
          rw [← e]
          exact Finset.inter_subset_left
        have h4 := ((hlk _).mpr hβ').2
        refine hK _ h4 _ ?_
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · have hx' : x ∈ α ∪ β := by
            rw [← he]
            exact Finset.mem_union_left _ h
          rcases Finset.mem_union.mp hx' with h' | h'
          · exact Finset.mem_union_right _ (hαs h')
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hβ h'⟩)
        · exact Finset.mem_union_right _ h
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨h4, h5⟩ := (lemA ρ).mpr ⟨h1, h2⟩
      refine ⟨h4, h5, ?_⟩
      rw [mK']
      right
      have hβ0 : ρ \ σ ⊂ τ := by
        apply (hlk _).mp
        refine ⟨Finset.sdiff_disjoint, ?_⟩
        rw [Finset.sdiff_union_self_eq_union]
        exact h3
      refine ⟨ρ ∩ σ, τ, ?_, subset_rfl, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
        intro e
        apply h2
        rw [← e]
        exact Finset.inter_subset_left
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (h | h)
          · by_cases hx : x ∈ σ
            · exact Or.inl ⟨h, hx⟩
            · exact Or.inr (hβ0.subset (Finset.mem_sdiff.mpr ⟨h, hx⟩))
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h.1
          · exact Or.inr h
  have hst : stellar K σ v = stellar K' τ v := by
    ext ρ
    exact or_congr (lemA ρ).symm (and_congr_right fun _ => (lemB _).symm)
  have hσK' : σ ∉ K' := by
    intro h
    rcases (mK' _).mp h with ⟨_, h⟩ | ⟨α, β, hα, hβ, he⟩
    · exact h subset_rfl
    · obtain ⟨hαs, hαn⟩ := Finset.ssubset_iff_subset_ne.mp hα
      apply hαn
      refine Finset.Subset.antisymm hαs ?_
      intro x hx
      have hx' : x ∈ α ∪ β := by
        rw [← he]
        exact hx
      rcases Finset.mem_union.mp hx' with h | h
      · exact h
      · exact absurd (hβ h) (Finset.disjoint_left.mp hd hx)
  have hσN : σ ∉ N := fun h => hσK' (hNK' h)
  have hτN : τ ∉ N := fun h => hτK (hNK h)
  have hτne : τ.Nonempty := by
    have := (hlk ∅).mp ⟨Finset.disjoint_empty_left σ, by rw [Finset.empty_union]; exact hσK⟩
    exact Finset.nonempty_iff_ne_empty.mpr (fun e => by rw [e] at this; exact (lt_irrefl _ this))
  have hτK' : τ ∈ K' := by
    rw [mK']
    right
    refine ⟨∅, τ, ?_, subset_rfl, by rw [Finset.empty_union]⟩
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.empty_subset σ, fun e => by
      rw [← e] at hσne
      exact Finset.not_nonempty_empty hσne⟩
  have hcK' : IsComplex K' := by
    intro ρ hρ ρ' hsub
    rw [mK'] at hρ ⊢
    rcases hρ with ⟨h1, h2⟩ | ⟨α, β, hα, hβ, rfl⟩
    · exact Or.inl ⟨hK _ h1 _ hsub, fun hs => h2 (hs.trans hsub)⟩
    · right
      obtain ⟨hαs, hαn⟩ := Finset.ssubset_iff_subset_ne.mp hα
      refine ⟨ρ' ∩ α, ρ' ∩ β, ?_, Finset.inter_subset_right.trans hβ, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right.trans hαs, ?_⟩
        intro e
        apply hαn
        refine Finset.Subset.antisymm hαs ?_
        rw [← e]
        exact Finset.inter_subset_right
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx
          rcases Finset.mem_union.mp (hsub hx) with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (h | h)
          · exact h.1
          · exact h.1
  have hcT : IsComplex (stellar K σ v) := by
    intro ρ hρ ρ' hsub
    rcases hρ with ⟨h1, h2⟩ | ⟨hvρ, h0, h2, hu⟩
    · exact Or.inl ⟨hK _ h1 _ hsub, fun hs => h2 (hs.trans hsub)⟩
    · by_cases hv' : v ∈ ρ'
      · have sub : ρ'.erase v ⊆ ρ.erase v := Finset.erase_subset_erase v hsub
        exact Or.inr ⟨hv', hK _ h0 _ sub, fun hs => h2 (hs.trans sub),
          hK _ hu _ (Finset.union_subset_union sub subset_rfl)⟩
      · have sub : ρ' ⊆ ρ.erase v := fun x hx =>
          Finset.mem_erase.mpr ⟨fun e => hv' (e ▸ hx), hsub hx⟩
        exact Or.inl ⟨hK _ h0 _ sub, fun hs => h2 (hs.trans sub)⟩
  have hNT : N ⊆ stellar K σ v := by
    intro ρ hρ
    exact Or.inl ⟨hNK hρ, fun hs => hσN (hN _ hρ _ hs)⟩
  have hvK' : ∀ ρ ∈ K', v ∉ ρ := by
    intro ρ hρ hvρ
    rcases (mK' _).mp hρ with ⟨h, _⟩ | ⟨α, β, hα, hβ, rfl⟩
    · exact hv _ h hvρ
    · rcases Finset.mem_union.mp hvρ with h | h
      · exact hv _ hσK (hα.subset h)
      · exact hvτ (hβ h)
  exact ⟨hcK', hst, hcT, hNT, ⟨σ, v, hσK, hσne, hσN, hv, rfl⟩,
    ⟨τ, v, hτK', hτne, hτN, hvK', hst⟩⟩
