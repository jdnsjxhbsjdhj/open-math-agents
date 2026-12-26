import OMAReductions.R_Erdos644_erdos_644_parts_ii_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R2_H2_R1.H2 := by
  classical
  intro q hq k l hk hkl
  apply Nat.cast_le.mpr
  apply ENat.toNat_le_toNat _ (Erdos644.transversalBound_lt_top l q (by omega)).ne
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf fun b ↦ le_iInf fun hb ↦ iInf_le_of_le b (iInf_le_of_le ?_ le_rfl)
  intro V F hu hl
  by_cases hV : Nonempty V
  · letI : Inhabited V := Classical.inhabited_of_nonempty hV
    let pick := fun e : Finset V ↦ if h : e.Nonempty then h.choose else default
    let base := fun x : V ↦ (x, (0 : ℕ))
    let extra := fun e : Finset V ↦ fun i : ℕ ↦ (pick e, i + 1)
    let pad := fun e : Finset V ↦ e.image base ∪ (Finset.range (l - k)).image (extra e)
    let proj := fun s : Finset (V × ℕ) ↦ s.image Prod.fst
    have recover : ∀ e ∈ F, proj (pad e) = e := by
      intro e he
      have hn := Finset.card_pos.mp (by rw [hu e he]; exact hk)
      have hp : pick e ∈ e := by simp only [pick, dif_pos hn]; exact hn.choose_spec
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rcases Finset.mem_union.mp hy with hy | hy <;>
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        · exact hz
        · exact hp
      · exact fun hx ↦ Finset.mem_image.mpr ⟨base x,
          Finset.mem_union_left _ (Finset.mem_image_of_mem base hx), rfl⟩
    have uniform : ∀ s ∈ pad '' F, s.card = l := by
      rintro _ ⟨e, he, rfl⟩
      have hd : Disjoint (e.image base) ((Finset.range (l - k)).image (extra e)) := by
        simp [Finset.disjoint_left, base, extra]
      unfold pad
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ (show Function.Injective base by
          intro x y h; simpa [base] using h),
        Finset.card_image_of_injective _ (show Function.Injective (extra e) by
          intro x y h; simpa [extra] using h), Finset.card_range, hu e he]
      omega
    have localHit : ∀ E : Finset (Finset (V × ℕ)), (↑E : Set _) ⊆ pad '' F →
        E.card ≤ q → (E : Set (Finset (V × ℕ))).HasFiniteTransversal 2 := by
      intro E hE hcard
      have sub : (↑(E.image proj) : Set _) ⊆ F := by
        intro s hs
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨e, he, rfl⟩ := hE ht
        rwa [recover e he]
      obtain ⟨S, hS, hit⟩ := hl _ sub (Finset.card_image_le.trans hcard)
      refine ⟨S.image base, Finset.card_image_le.trans hS, ?_⟩
      intro t ht
      obtain ⟨e, he, rfl⟩ := hE ht
      have hm := Finset.mem_image_of_mem proj (show pad e ∈ E from ht)
      rw [recover e he] at hm
      obtain ⟨x, hx, hxe⟩ := hit e hm
      exact ⟨base x, Finset.mem_image_of_mem base hx,
        Finset.mem_union_left _ (Finset.mem_image_of_mem base hxe)⟩
    obtain ⟨S, hS, hit⟩ := hb _ _ uniform localHit
    refine ⟨proj S, Finset.card_image_le.trans hS, ?_⟩
    intro e he
    obtain ⟨y, hy, hye⟩ := hit (pad e) ⟨e, he, rfl⟩
    refine ⟨y.1, Finset.mem_image_of_mem Prod.fst hy, ?_⟩
    exact (recover e he) ▸ (show y.1 ∈ proj (pad e) from Finset.mem_image_of_mem Prod.fst hye)
  · refine ⟨∅, by simp, ?_⟩
    intro e he
    obtain ⟨x, _⟩ := Finset.card_pos.mp (by rw [hu e he]; exact hk)
    exact (hV ⟨x⟩).elim
