import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3.H1 := by
  classical
  intro α β ι _ _ _ W A E f g hcap hedge
  let clean (S : Finset α) := S.filter fun p =>
    ∀ q ∈ S, f q = f p ∨ g q = g p → q = p
  let r := fun i S => E i ⊆ clean S
  let c := fun S => (A.filter (fun i => r i S)).card
  obtain ⟨S, hS, hm⟩ := W.powerset.exists_max_image c ⟨W, by simp⟩
  refine ⟨clean S, (Finset.filter_subset _ _).trans (Finset.mem_powerset.mp hS), ?_, ?_, ?_⟩
  · intro x hx y hy he
    exact (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 (Or.inl he)
  · intro x hx y hy he
    exact (Finset.mem_filter.mp hy).2 x (Finset.mem_filter.mp hx).1 (Or.inr he)
  let m := 2 ^ (W.card - 12)
  have lower (i) (hi : i ∈ A) : m ≤ (W.powerset.bipartiteAbove r i).card := by
    obtain ⟨hW, h4, hf, hg⟩ := hedge i hi
    let F (k : α → β) (p : α) := W.filter fun q => k q = k p
    let b := fun p => F f p ∪ F g p
    let B := (E i).biUnion b
    have hB : B.card ≤ 12 := by
      apply le_trans (Finset.card_biUnion_le_card_mul (E i) b 3 ?_)
      · rw [h4]
      · intro p hp
        obtain ⟨ha, hb⟩ := hcap p (hW hp)
        have hc := Finset.card_union_add_card_inter (F f p) (F g p)
        have hd : 0 < (F f p ∩ F g p).card :=
          Finset.card_pos.mpr ⟨p, by simp [F, hW hp]⟩
        dsimp [b, F] at hc hd ⊢
        omega
    have hE : E i ⊆ B := fun p hp =>
      Finset.mem_biUnion.mpr ⟨p, hp, by simp [b, F, hW hp]⟩
    apply le_trans (show m ≤ (W \ B).powerset.card by
      rw [Finset.card_powerset, Finset.card_sdiff]
      apply Nat.pow_le_pow_right (by decide)
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := B) (s₂ := W))
      omega)
    apply Finset.card_le_card_of_injOn (fun T => T ∪ E i)
    · intro T hT
      have ht := Finset.mem_powerset.mp hT
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (ht.trans Finset.sdiff_subset) hW), ?_⟩
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hp, ?_⟩
      intro q hq he
      rcases Finset.mem_union.mp hq with hq | hq
      · obtain ⟨hw, hn⟩ := Finset.mem_sdiff.mp (ht hq)
        exact (hn (Finset.mem_biUnion.mpr ⟨p, hp, by simpa [b, F, hw] using he⟩)).elim
      · exact he.elim (hf hq hp) (hg hq hp)
    · intro T hT U hU he
      have aux (V : Finset α) (hv : V ∈ (W \ B).powerset) : (V ∪ E i) \ E i = V := by
        ext x
        have h (hx : x ∈ V) : x ∉ E i :=
          fun he => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hv hx)).2 (hE he)
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      exact (aux T hT).symm.trans ((congrArg (· \ E i) he).trans (aux U hU))
  have hc := Finset.card_mul_le_card_mul r lower hm
  rw [Finset.card_powerset] at hc
  have hp : 2 ^ W.card ≤ 4096 * m := by
    calc
      _ ≤ 2 ^ (12 + (W.card - 12)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by rw [pow_add]; rfl
  change A.card ≤ 4096 * c S
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m from Nat.pow_pos (by decide))
  exact hc.trans ((Nat.mul_le_mul_right (c S) hp).trans_eq (by ac_rfl))
