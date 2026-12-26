import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1
-- Credit: @evowizz

/-- A finite set `S` of indices has at least `S.card - 1` ordered pairs: pair the least element
with each of the others. If `col` is constant on `S`, all of these pairs are monochromatic. -/
lemma card_le_one_add_mono_pairs {k : ℕ} (col : Fin k → Fin 9) (S : Finset (Fin k))
    (h : ∀ i ∈ S, ∀ j ∈ S, col i = col j) :
    S.card ≤ 1 + ((S ×ˢ S).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2).card := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hm := S.min'_mem hS
    have hle : (S.erase (S.min' hS)).card ≤
        ((S ×ˢ S).filter fun q => q.1 < q.2 ∧ col q.1 = col q.2).card := by
      refine Finset.card_le_card_of_injOn (fun j => (S.min' hS, j)) ?_ ?_
      · intro j hj
        have hj' := Finset.mem_erase.mp (Finset.mem_coe.mp hj)
        simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
        exact ⟨⟨hm, hj'.2⟩, lt_of_le_of_ne (S.min'_le j hj'.2) (Ne.symm hj'.1), h _ hm _ hj'.2⟩
      · intro a _ b _ hab
        exact (Prod.mk.inj hab).2
    have hc := Finset.card_erase_add_one hm
    omega

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro k col S hlt
  by_contra hno
  push Not at hno
  exact absurd (card_le_one_add_mono_pairs col S hno) (not_le.mpr hlt)
