import OMAReductions.R_Erdos1159_erdos_1159_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1159_erdos_1159_R1_H2_R1.H2 := by
  classical
  intro q inc hl hpp hll A small arc l external
  let I := Fin (q ^ 2 + q + 1)
  -- Choose a forbidden point for each pair, with arbitrary values for unused pairs.
  have forbid (p : I × I) :
      ∃ y : I, ∀ m, p.1 ≠ p.2 → inc p.1 m → inc p.2 m → m ≠ l →
        ∀ x, inc x m → inc x l → x = y := by
    by_cases h : ∃ m, p.1 ≠ p.2 ∧ inc p.1 m ∧ inc p.2 m ∧ m ≠ l
    · obtain ⟨m, ne, ha, hb, hm⟩ := h
      obtain ⟨y, hy, _⟩ := hll m l hm
      refine ⟨y, ?_⟩
      intro n _ hn hn' _ x hx hxl
      have e : n = m := (hpp _ _ ne).unique ⟨hn, hn'⟩ ⟨ha, hb⟩
      subst n
      exact (hll m l hm).unique ⟨hx, hxl⟩ hy
    exact ⟨p.1, fun m ne ha hb hm => (h ⟨m, ne, ha, hb, hm⟩).elim⟩
  choose f hf using forbid
  let bad := (A ×ˢ A).image f
  have bound : bad.card ≤ q := by
    apply le_trans Finset.card_image_le
    rw [Finset.card_product, ← pow_two]
    exact small
  have escape : ¬ (Finset.univ.filter fun x => inc x l) ⊆ bad := by
    intro h
    have hc := Finset.card_le_card h
    rw [hl] at hc
    omega
  obtain ⟨x, hx, free⟩ := Finset.not_subset.mp escape
  have hxl := (Finset.mem_filter.mp hx).2
  refine ⟨x, hxl, ?_⟩
  intro m
  rw [Finset.filter_insert]
  split
  · next hxm =>
      apply le_trans (Finset.card_insert_le _ _)
      suffices (A.filter fun p => inc p m).card ≤ 1 by omega
      by_contra! many
      obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.mp many
      obtain ⟨aa, am⟩ := Finset.mem_filter.mp ha
      obtain ⟨ba, bm⟩ := Finset.mem_filter.mp hb
      have hm : m ≠ l := fun e => external ⟨a, aa, e ▸ am⟩
      exact free (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨aa, ba⟩, (hf (a, b) m ne am bm hm x hxm hxl).symm⟩)
  · exact arc m
