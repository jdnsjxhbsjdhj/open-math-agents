import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R2

open Erdos142 Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R2.H2 := by
  intro k N _
  have bound (m : ℕ) (A : Finset ℕ) (ha : A ⊆ Icc 1 m)
      (hf : (A : Set ℕ).IsAPOfLengthFree k) : A.card ≤ r k m := by
    unfold r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨A, ha, hf, rfl⟩
    refine ⟨(Icc 1 m).card, ?_⟩
    rintro _ ⟨B, hb, _, rfl⟩
    exact card_le_card hb
  have twice (m : ℕ) : r k (m + m) ≤ r k m + r k m := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply csSup_le'
    rintro _ ⟨S, hs, hf, rfl⟩
    rw [← card_filter_add_card_filter_not (fun x => x ≤ m)]
    apply Nat.add_le_add
    · apply bound
      · intro x hx
        obtain ⟨h, h'⟩ := mem_filter.mp hx
        exact mem_Icc.mpr ⟨(mem_Icc.mp (hs h)).1, h'⟩
      · exact fun t ht => hf t (fun x hx => (mem_filter.mp (ht hx)).1)
    · let B := S.filter (fun x => ¬ x ≤ m)
      have high {x : ℕ} (hx : x ∈ B) : m < x := lt_of_not_ge (mem_filter.mp hx).2
      have inj : Set.InjOn (fun x : ℕ => x - m) (B : Set ℕ) := by
        intro x hx y hy he
        have := high hx
        have := high hy
        dsimp at he
        omega
      change B.card ≤ r k m
      rw [← card_image_of_injOn inj]
      apply bound
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        have := high hy
        have := (mem_Icc.mp (hs (mem_filter.mp hy).1)).2
        rw [mem_Icc]
        omega
      · rintro t ht ⟨a, d, hc, he⟩
        apply hf ((fun x => m + x) '' t)
        · rintro _ ⟨x, hx, rfl⟩
          obtain ⟨y, hy, rfl⟩ := mem_image.mp (ht hx)
          change m + (y - m) ∈ S
          rw [Nat.add_sub_of_le (high hy).le]
          exact (mem_filter.mp hy).1
        · refine ⟨m + a, d, ?_, ?_⟩
          · exact (ENat.card_congr (Equiv.Set.image _ t (add_right_injective m)).symm).trans hc
          · rw [he]
            ext x
            simp [add_assoc]
  have h := twice (N + N)
  rw [show 4 * N = N + N + (N + N) by omega]
  have := twice N
  omega
