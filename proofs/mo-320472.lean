import OMAStatements.S_mo_320472

open OMA.S_mo_320472 TopologicalSpace CofiniteTopology

-- Network: images of a countable basis of the usual line (CofiniteTopology.continuous_of).
-- Borel sets are countable or cocountable by generateFrom_induction; then pick two points outside a countable union.
theorem OMA.solution : type_of% @OMA.S_mo_320472.main := by
  refine ⟨CofiniteTopology ℝ, _, inferInstance, ⟨Set.image of '' countableBasis ℝ, (countable_countableBasis ℝ).image _, fun U hU x hx => ?_⟩, ?_⟩
  · obtain ⟨B, hB, h1, h2⟩ := (isBasis_countableBasis ℝ).exists_subset_of_mem_open (a := of.symm x) (by simpa) (continuous_of.isOpen_preimage U hU)
    exact ⟨_, ⟨B, hB, rfl⟩, ⟨_, h1, by simp⟩, by simpa [Set.image_subset_iff]⟩
  rintro ⟨𝒩, hc, hbor, hnet⟩
  classical
  have hE : (⋃ N ∈ 𝒩, if N.Countable then N else Nᶜ).Countable := hc.biUnion fun N hN => by
    split_ifs with h
    · exact h
    refine (MeasurableSpace.generateFrom_induction _ (fun s _ => s.Countable ∨ sᶜ.Countable) (fun t ht _ => (isOpen_iff'.1 ht).imp (by simp [·]) Set.Finite.countable) (.inl Set.countable_empty) (fun t _ h => by simpa [or_comm] using h) ?_ N (hbor N hN)).resolve_left h
    intro s _ h
    rw [Set.countable_iUnion_iff, Set.compl_iUnion]
    by_cases H : ∀ i, (s i).Countable
    · exact .inl H
    push Not at H
    obtain ⟨i, hi⟩ := H
    exact .inr (((h i).resolve_left hi).mono (Set.iInter_subset _ i))
  have : ∀ S : Set (CofiniteTopology ℝ), S.Countable → ∃ x, x ∉ S := fun S hS => by
    by_contra! h
    exact Set.not_countable_univ ((hS.preimage of.injective).mono fun x _ => h (of x))
  obtain ⟨x, hx⟩ := this _ hE
  obtain ⟨y, hy⟩ := this _ (hE.insert x)
  obtain ⟨N, hN, hxN, hNy⟩ := hnet {y}ᶜ isOpen_compl_singleton x (by aesop)
  by_cases h : N.Countable <;> aesop
