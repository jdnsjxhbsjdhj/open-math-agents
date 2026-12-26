import OMAReductions.R_Erdos544_erdos_544_parts_ii_R2_H2_R1

open SimpleGraph Finset

private theorem ramseyBound (a b : ℕ) :
    ∃ N : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)), N ≤ s.card →
      (∃ t ⊆ s, G.IsNClique a t) ∨ (∃ t ⊆ s, Gᶜ.IsNClique b t) := by
  classical
  induction a generalizing b with
  | zero =>
    exact ⟨0, fun _ _ _ => Or.inl ⟨∅, empty_subset _, by simp⟩⟩
  | succ a ih =>
    induction b with
    | zero =>
      exact ⟨0, fun _ _ _ => Or.inr ⟨∅, empty_subset _, by simp⟩⟩
    | succ b jh =>
      obtain ⟨A, hA⟩ := ih (b + 1)
      obtain ⟨B, hB⟩ := jh
      refine ⟨A + B + 1, ?_⟩
      intro n G s hs
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < s.card by omega)
      have counts := (s.erase v).card_filter_add_card_filter_not (G.Adj v)
      rw [card_erase_of_mem hv] at counts
      by_cases h : A ≤ ((s.erase v).filter (G.Adj v)).card
      · rcases hA G _ h with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
        · exact Or.inl ⟨insert v t, insert_subset hv (ht.trans
            ((filter_subset _ _).trans (erase_subset _ _))),
            hc.insert fun w hw => (mem_filter.mp (ht hw)).2⟩
        · exact Or.inr ⟨t, ht.trans ((filter_subset _ _).trans (erase_subset _ _)), hc⟩
      · have hb : B ≤ ((s.erase v).filter fun w => ¬ G.Adj v w).card := by omega
        rcases hB G _ hb with ⟨t, ht, hc⟩ | ⟨t, ht, hc⟩
        · exact Or.inl ⟨t, ht.trans ((filter_subset _ _).trans (erase_subset _ _)), hc⟩
        · refine Or.inr ⟨insert v t, insert_subset hv (ht.trans
            ((filter_subset _ _).trans (erase_subset _ _))), hc.insert ?_⟩
          intro w hw
          obtain ⟨he, hn⟩ := mem_filter.mp (ht hw)
          exact ⟨(mem_erase.mp he).1.symm, hn⟩

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R2_H2_R1.H1 := by
  intro a b hab
  unfold classicalRamsey graphRamsey
  apply Nat.sInf_le
  intro G
  have hex : {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (completeGraph (Fin 3)).IsContained C ∨ (completeGraph (Fin b)).IsContained Cᶜ}.Nonempty := by
    obtain ⟨N, hN⟩ := ramseyBound 3 b
    refine ⟨N, ?_⟩
    intro C
    rcases hN C univ (by simp) with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
    · exact Or.inl ((not_cliqueFree_iff_top_isContained _).mp fun hf => hf t ht)
    · exact Or.inr ((not_cliqueFree_iff_top_isContained _).mp fun hf => hf t ht)
  exact (Nat.sInf_mem hex G).imp_right fun h =>
    (not_cliqueFree_iff_top_isContained _).mp fun hf => h.not_cliqueFree (hf.mono hab)
