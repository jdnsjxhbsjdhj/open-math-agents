import OMAReductions.R_Erdos1178_erdos_1178_R1_H3_R2

open Finset

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R1_H3_R2.H1 := by
  classical
  intro n r e hr _ H
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    intro uniform bounded
    by_cases h : H = ∅
    · subst H
      exact ⟨∅, id, by simp⟩
    obtain ⟨E, hE⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨A, hAE, hA⟩ := exists_subset_card_eq (hr.trans_eq (uniform E hE).symm)
    let D := (A.powersetCard 2).biUnion fun P => H.filter (P ⊆ ·)
    have cost : D.card ≤ 3 * e := by
      refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => e) ?_).trans ?_)
      · intro P hp
        exact (bounded P (mem_powersetCard.mp hp).2).le
      · simp [card_powersetCard, hA, show Nat.choose 3 2 = 3 by decide]
    have discard (B : Finset (Fin n)) (hb : B ∈ H) (hc : 2 ≤ (A ∩ B).card) :
        B ∈ D := by
      obtain ⟨P, hp, hc'⟩ := exists_subset_card_eq hc
      exact mem_biUnion.mpr ⟨P, mem_powersetCard.mpr ⟨hp.trans inter_subset_left, hc'⟩,
        mem_filter.mpr ⟨hb, hp.trans inter_subset_right⟩⟩
    have gone : E ∈ D := discard E hE (by rw [inter_eq_left.mpr hAE, hA]; decide)
    have small : H \ D ⊂ H := ⟨sdiff_subset, fun hs => (mem_sdiff.mp (hs hE)).2 gone⟩
    obtain ⟨T, f, size, triples, linear, inj, lift⟩ :=
      ih (H \ D) small (fun B hb => uniform B (small.1 hb))
        (fun P hp => lt_of_le_of_lt (card_le_card (filter_subset_filter _ small.1))
          (bounded P hp))
    have sep (B : Finset (Fin n)) (hb : B ∈ T) : (A ∩ B).card ≤ 1 := by
      obtain ⟨hm, hs⟩ := lift B hb
      obtain ⟨hf, hn⟩ := mem_sdiff.mp hm
      by_contra! hc
      exact hn (discard _ hf (le_trans hc (card_le_card (inter_subset_inter
        (Subset.refl A) hs))))
    have fresh : A ∉ T := by
      intro ha
      have := sep A ha
      simp [hA] at this
    have diff (B : Finset (Fin n)) (hb : B ∈ T) : f B ≠ E := by
      intro eq
      exact (mem_sdiff.mp (lift B hb).1).2 (eq.symm ▸ gone)
    let g := fun B => if B = A then E else f B
    have old (B : Finset (Fin n)) (hb : B ∈ T) : g B = f B :=
      if_neg (show B ≠ A from fun eq => fresh (eq ▸ hb))
    have new : g A = E := if_pos rfl
    refine ⟨insert A T, g, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, Nat.mul_add, Nat.mul_one]
      have hc : H.card ≤ (H \ D).card + D.card := by
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        intro B hb
        by_cases hd : B ∈ D
        · exact mem_union.mpr (.inr hd)
        · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hb, hd⟩))
      exact hc.trans (Nat.add_le_add size cost)
    · intro B hb
      rcases mem_insert.mp hb with rfl | hb
      · exact hA
      · exact triples B hb
    · intro B hb C hc ne
      rcases mem_insert.mp hb with rfl | hbt <;> rcases mem_insert.mp hc with rfl | hct
      · exact (ne rfl).elim
      · exact sep _ hct
      · rw [inter_comm]
        exact sep _ hbt
      · exact linear _ hbt _ hct ne
    · intro B hb C hc eq
      rcases mem_insert.mp hb with rfl | hbt <;> rcases mem_insert.mp hc with rfl | hct
      · rfl
      · rw [new, old _ hct] at eq
        exact (diff _ hct eq.symm).elim
      · rw [old _ hbt, new] at eq
        exact (diff _ hbt eq).elim
      · rw [old _ hbt, old _ hct] at eq
        exact inj hbt hct eq
    · intro B hb
      rcases mem_insert.mp hb with rfl | hb
      · rw [new]
        exact ⟨hE, hAE⟩
      · rw [old _ hb]
        exact ⟨small.1 (lift B hb).1, (lift B hb).2⟩
