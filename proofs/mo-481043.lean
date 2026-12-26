import OMAStatements.S_mo_481043

open OMA.S_mo_481043

theorem OMA.ulam (X : Type) (hX : Cardinal.mk X ≤ Cardinal.aleph 1)
    (μ : @MeasureTheory.Measure X ⊤) (h0 : ∀ x : X, μ {x} = 0) (hfin : μ Set.univ ≠ ⊤) :
    μ Set.univ = 0 := by
  by_contra hpos
  have : MeasureTheory.NullSingletonClass μ := ⟨h0⟩
  obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq X
  have hcount : ∀ b : X, {a | r a b}.Countable := by
    intro b
    have h1 := Cardinal.card_typein_lt (r := r) b hord
    rw [Ordinal.card_typein] at h1
    have h2 : Cardinal.mk {a // r a b} < Cardinal.aleph 1 := lt_of_lt_of_le h1 hX
    rw [Cardinal.lt_aleph_one_iff] at h2
    exact Cardinal.le_aleph0_iff_set_countable.mp h2
  choose f hf using fun b => Set.countable_iff_exists_injOn.mp (hcount b)
  have hnull : ∀ s : Set X, s.Countable → μ s = 0 := fun s hs => hs.measure_zero μ
  have hex : ∀ a : X, ∃ n : ℕ, μ {b | r a b ∧ f b a = n} ≠ 0 := by
    intro a
    by_contra hall
    push Not at hall
    have hU : μ (⋃ n : ℕ, {b | r a b ∧ f b a = n}) = 0 :=
      MeasureTheory.measure_iUnion_null_iff.mpr hall
    have hC : μ {b | ¬ r a b} = 0 := by
      apply hnull
      apply ((hcount a).insert a).mono
      intro b hb
      rcases trichotomous_of r a b with h | h | h
      · exact absurd h hb
      · exact Or.inl h.symm
      · exact Or.inr h
    apply hpos
    apply le_antisymm _ zero_le
    calc μ Set.univ ≤ μ ((⋃ n : ℕ, {b | r a b ∧ f b a = n}) ∪ {b | ¬ r a b}) := by
          apply MeasureTheory.measure_mono
          intro b _
          by_cases h : r a b
          · exact Or.inl (Set.mem_iUnion.mpr ⟨f b a, h, rfl⟩)
          · exact Or.inr h
      _ ≤ μ (⋃ n : ℕ, {b | r a b ∧ f b a = n}) + μ {b | ¬ r a b} :=
          MeasureTheory.measure_union_le _ _
      _ = 0 := by rw [hU, hC, add_zero]
  choose n hn using hex
  have hk : ∃ k : ℕ, ¬ {a | n a = k}.Countable := by
    by_contra hall
    push Not at hall
    apply hpos
    apply hnull
    have : (Set.univ : Set X) = ⋃ k : ℕ, {a | n a = k} := by
      ext a
      simp
    rw [this]
    exact Set.countable_iUnion hall
  obtain ⟨k, hk⟩ := hk
  apply hk
  have key := MeasureTheory.Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
    (As := fun a : X => {b | r a b ∧ f b a = k})
    (fun _ => MeasurableSpace.measurableSet_top) ?_ ?_
  · apply key.mono
    intro a ha
    have h1 : n a = k := ha
    have h2 := hn a
    rw [h1] at h2
    exact pos_iff_ne_zero.mpr h2
  · intro a a2 hne
    apply Set.disjoint_left.mpr
    rintro b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact hne (hf b h1 h3 (h2.trans h4.symm))
  · exact ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono (Set.subset_univ _))

theorem OMA.solution : type_of% @OMA.S_mo_481043.main := by
  refine ⟨OMA.ulam, ?_⟩
  rintro hCH ⟨μ, hμ⟩
  have h1 : μ (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [hμ _ measurableSet_Icc, Real.volume_Icc]
    simp
  have hs : ∀ x : ℝ, μ {x} = 0 := fun x => by
    rw [hμ _ (measurableSet_singleton x), Real.volume_singleton]
  have hu : (μ.restrict (Set.Icc (0 : ℝ) 1)) Set.univ = 1 := by
    rw [MeasureTheory.Measure.restrict_apply_univ, h1]
  have h := OMA.ulam ℝ (by rw [Cardinal.mk_real, hCH]) (μ.restrict (Set.Icc (0 : ℝ) 1))
    (fun x => le_antisymm
      ((MeasureTheory.Measure.le_iff'.1 MeasureTheory.Measure.restrict_le_self _).trans (hs x).le)
      zero_le)
    (by rw [hu]; exact ENNReal.one_ne_top)
  rw [hu] at h
  exact one_ne_zero h
