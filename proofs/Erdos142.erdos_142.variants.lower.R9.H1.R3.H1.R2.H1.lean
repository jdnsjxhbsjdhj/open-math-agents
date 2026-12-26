import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R2

open Erdos142 Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R2.H1 := by
  intro k _ M
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  have block (b : ℕ) (T : Finset ℕ) (sub : T ⊆ S)
      (bounds : ∀ x ∈ T, b < x ∧ x ≤ b + M) : T.card ≤ r k M := by
    let f := fun x : ℕ => x - b
    have inj : Set.InjOn f (T : Set ℕ) := by
      intro x hx y hy he
      have := bounds x hx
      have := bounds y hy
      dsimp [f] at he
      omega
    rw [← card_image_of_injOn inj]
    apply le_csSup
    · refine ⟨(Icc 1 M).card, ?_⟩
      rintro _ ⟨U, hu, _, rfl⟩
      exact card_le_card hu
    refine ⟨T.image f, ?_, ?_, rfl⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := bounds x hx
      rw [mem_Icc]
      dsimp [f]
      omega
    · rintro t ht ⟨a, d, hc, he⟩
      let g := fun x : ℕ => b + x
      apply hf (g '' t)
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (ht hy)
        have h := (bounds x hx).1
        simpa [g, f, Nat.add_sub_of_le h.le] using sub hx
      · refine ⟨b + a, d, ?_, ?_⟩
        · have hg : Function.Injective g := fun _ _ h => Nat.add_left_cancel h
          exact (ENat.card_congr (Equiv.Set.imageOfInjOn g t hg.injOn).symm).trans hc
        · rw [he]
          ext x
          simp [Set.mem_image, g, add_assoc]
  rw [two_mul (sSup _), ← card_filter_add_card_filter_not (fun x => x ≤ M)]
  apply Nat.add_le_add
  · apply block 0 _ (filter_subset _ _)
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    have := mem_Icc.mp (hS h)
    omega
  · apply block M _ (filter_subset _ _)
    intro x hx
    obtain ⟨h, h'⟩ := mem_filter.mp hx
    have := mem_Icc.mp (hS h)
    omega
