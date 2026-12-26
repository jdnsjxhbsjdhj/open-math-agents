import OMAReductions.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1_H1_R1

open Finset

private lemma greedy (R : Finset (ℕ × ℕ)) (L : ℕ) (symmR : ∀ {a b : ℕ}, (a,b) ∈ R → (b,a) ∈ R) (V : Finset ℕ)
    (hd : ∀ x ∈ V, (x,x) ∈ R) :
    ∃ W ⊆ V, 2 * L * V.card ≤ W.card * L^2 + (∑ x ∈ V, (V.filter fun y => (x,y) ∈ R).card) ∧
      ∀ x ∈ W, ∀ y ∈ W, x ≠ y → (x,y) ∉ R ∧ (y,x) ∉ R := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases h : V.Nonempty
    · let f := fun x => (V.filter fun y => (x,y) ∈ R).card
      obtain ⟨x,hx,hmin⟩ := exists_min_image V f h
      let D := V.filter fun y => (x,y) ∈ R
      have dx : x ∈ D := mem_filter.mpr ⟨hx, hd x hx⟩
      have sub : D ⊆ V := filter_subset _ _
      have lt : V \ D ⊂ V := ⟨sdiff_subset, fun hs => (mem_sdiff.mp (hs hx)).2 dx⟩
      obtain ⟨W,hw,hsize,hfree⟩ := ih _ lt (fun y hy => hd y (lt.1 hy))
      have out (y : ℕ) (hy : y ∈ W) : (x,y) ∉ R :=
        fun he => (mem_sdiff.mp (hw hy)).2 (mem_filter.mpr ⟨lt.1 (hw hy), he⟩)
      refine ⟨insert x W, insert_subset hx (hw.trans lt.1), ?_, ?_⟩
      · rw [card_insert_of_notMem (fun hxw => out x hxw (hd x hx))]
        have lower : D.card * D.card ≤ ∑ y ∈ D, f y := by
          simpa [D, f] using sum_le_sum (s := D) (f := fun _ => D.card)
            (g := f) (fun y hy => hmin y (sub hy))
        have upper : (∑ y ∈ V \ D, ((V \ D).filter fun z => (y,z) ∈ R).card) ≤
            ∑ y ∈ V \ D, f y :=
          sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ sdiff_subset)
        change _ ≤ _ + ∑ y ∈ V, f y
        rw [← sum_sdiff sub]
        nlinarith [congrArg (fun t => 2 * L * t)
          (card_sdiff_add_card_eq_card sub), two_mul_le_add_sq L D.card]
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl | hwa <;> rcases mem_insert.mp hb with rfl | hwb
        · exact (hab rfl).elim
        · exact ⟨out b hwb, fun he => out b hwb (symmR he)⟩
        · exact ⟨fun he => out a hwa (symmR he), out a hwa⟩
        · exact hfree a hwa b hwb hab
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨∅, Subset.rfl, by simp⟩

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_ii_R1_H1_R1_H1_R1.H2 := by
  intro V E K hk he
  let R := E ∪ E.image Prod.swap ∪ V.image (fun x => (x,x))
  have symmR : ∀ {a b : ℕ}, (a,b) ∈ R → (b,a) ∈ R := by
    intro a b h
    simp [R, Prod.swap] at h ⊢
    grind
  have hd : ∀ x ∈ V, (x,x) ∈ R := fun x hx =>
    mem_union_right _ (mem_image_of_mem _ hx)
  obtain ⟨W,hw,hs,hf⟩ := greedy R (2*K) symmR V hd
  refine ⟨W, hw, ?_, fun a ha b hb hab h =>
    (hf a ha b hb hab.ne').1 (mem_union_left _ (mem_union_left _ h))⟩
  have count : (∑ x ∈ V, (V.filter fun y => (x,y) ∈ R).card) ≤ R.card := by
    calc
      _ ≤ ∑ x ∈ V, (R.filter fun p => p.1 = x).card := by
        refine sum_le_sum fun x _ => card_le_card_of_injOn (fun y => (x,y)) ?_ ?_
        · intro y hy
          exact mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩
        · exact fun _ _ _ _ h => congrArg Prod.snd h
      _ ≤ R.card := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le _ _
  have bound : R.card ≤ E.card + E.card + V.card :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) card_image_le)
  apply Nat.le_of_mul_le_mul_left _ hk
  nlinarith [Nat.mul_le_mul_left V.card hk]
