import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1_H2_R1.H1 := by
  intro C hC V E edges bound
  -- Allow edges outside W so the low-degree step can keep F unchanged.
  have aux : ∀ (W : Finset ℕ) (F : Finset (ℕ × ℕ)), F ⊆ E →
      ∃ A : Finset ℕ, A ⊆ W ∧ (∀ x ∈ A, ∀ y ∈ A, (x,y) ∉ F) ∧
        2 * C * W.card ≤ F.card + 2 * C * (2 * C) * A.card := by
    intro W
    induction W using Finset.strongInductionOn with
    | _ W ih =>
      intro F sub
      obtain h | ⟨x, hx⟩ := W.eq_empty_or_nonempty
      · exact ⟨∅, Finset.empty_subset _, by simp, by simp [h]⟩
      let I := F.filter (fun p => p.1 = x ∨ p.2 = x)
      by_cases hi : 2 * C ≤ I.card
      · obtain ⟨A, ha, free, size⟩ := ih (W.erase x) (Finset.erase_ssubset hx)
          (F \ I) ((Finset.sdiff_subset).trans sub)
        refine ⟨A, ha.trans (Finset.erase_subset _ _), ?_, ?_⟩
        · intro a h b k e
          apply free a h b k
          exact Finset.mem_sdiff.mpr ⟨e, fun m =>
            (Finset.mem_filter.mp m).2.elim (Finset.mem_erase.mp (ha h)).1
              (Finset.mem_erase.mp (ha k)).1⟩
        · have hs : I ⊆ F := Finset.filter_subset _ _
          rw [Finset.card_sdiff_of_subset hs] at size
          have hc := Finset.card_le_card hs
          calc
            _ = 2 * C * (W.erase x).card + 2 * C := by
              rw [← Nat.mul_succ, Nat.succ_eq_add_one, Finset.card_erase_add_one hx]
            _ ≤ _ := by omega
      · let N := I.image (fun p => if p.1 = x then p.2 else p.1)
        let U := W \ insert x N
        have hu : U ⊆ W := Finset.sdiff_subset
        have out : ∀ a ∈ U, a ≠ x ∧ a ∉ N := by
          intro a ha
          simpa using (Finset.mem_sdiff.mp ha).2
        have strict : U ⊂ W := ⟨hu, fun h => (out x (h hx)).1 rfl⟩
        obtain ⟨A, ha, free, size⟩ := ih U strict F sub
        have nx := fun a (h : a ∈ A) => out a (ha h)
        refine ⟨insert x A, Finset.insert_subset hx (ha.trans hu), ?_, ?_⟩
        · intro a ha0 b hb0 e
          rcases Finset.mem_insert.mp ha0 with rfl | h <;>
            rcases Finset.mem_insert.mp hb0 with rfl | k
          · exact (lt_irrefl _) (edges _ (sub e)).2.2
          · apply (nx b k).2
            exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨e, Or.inl rfl⟩, by simp⟩
          · apply (nx a h).2
            exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨e, Or.inr rfl⟩,
              by simp [(nx a h).1]⟩
          · exact free a h b k e
        · have hn : N.card ≤ I.card := Finset.card_image_le
          have hw : W.card ≤ U.card + 2 * C := by
            have h := Finset.card_le_card (show W ⊆ U ∪ insert x N from by
              intro a h
              by_cases m : a ∈ insert x N
              · exact Finset.mem_union_right _ m
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,m⟩))
            have h' := Finset.card_union_le U (insert x N)
            have h'' := Finset.card_insert_le x N
            omega
          rw [Finset.card_insert_of_notMem (fun h => (nx x h).1 rfl)]
          exact (Nat.mul_le_mul_left (2*C) hw).trans (by
            rw [Nat.mul_add, Nat.mul_succ, ← Nat.add_assoc]
            exact Nat.add_le_add_right size _)
  obtain ⟨A, ha, free, size⟩ := aux V E (Finset.Subset.refl _)
  refine ⟨A, ha, free, Nat.le_of_mul_le_mul_left ?_ (hC : 0 < C)⟩
  rw [show C * (4 * C * A.card) = 2 * C * (2 * C) * A.card by ring]
  rw [Nat.mul_assoc] at size
  omega
