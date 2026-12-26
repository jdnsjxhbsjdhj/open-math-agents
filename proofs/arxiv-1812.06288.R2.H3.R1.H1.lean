import OMAReductions.R_arxiv_1812_06288_R2_H3_R1

-- Step arxiv-1812.06288.R2.H3.R1.H1: hypothesis H1 of reduction arxiv-1812.06288.R2_H3_R1
-- Credit: @Stewasev
-- H1 := ∀ (V : Type) [Fintype V] (C : Set (Set V)) (f : V → V → Set V) (G : Set V),
--     C.ncard + 1 = Fintype.card V → 5 ≤ G.ncard →
--     (∀ x y, f x y = f y x) → (∀ x y, x ≠ y → f x y ∈ C) →
--     (∀ p ∈ G, ∀ L ∈ C, ∃ x y, x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ L = f x y) →
--     ∃ a b c d : V, a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ f a b = f c d

open Finset in
theorem OMA.solution : OMA.R_arxiv_1812_06288_R2_H3_R1.H1 := by
  intro V _ C f G hC hG hs hm ha
  classical
  by_contra! N
  -- two edges of the same color share a vertex
  have S : ∀ {a b c d : V}, a ≠ b → c ≠ d → f a b = f c d → a = c ∨ a = d ∨ b = c ∨ b = d :=
    fun h g e => by by_contra! k; exact N _ _ _ _ h g k.1 k.2.1 k.2.2.1 k.2.2.2 e
  obtain ⟨p, -⟩ := Set.nonempty_of_ncard_ne_zero (s := G) (by omega)
  rw [Set.ncard_eq_toFinset_card'] at hC hG
  -- star colors P (with a chosen center c) and the other colors Q
  let P := C.toFinset.filter fun L => ∃ v, ∀ x y, x ≠ y → f x y = L → x = v ∨ y = v
  let Q := C.toFinset \ P
  have : Nonempty V := ⟨p⟩
  choose! c hc using fun L (h : L ∈ P) => (mem_filter.1 h).2
  -- every color in Q is a triangle T L
  have : ∀ L ∈ Q, ∃ T : Finset V, #T = 3 ∧ ∀ x y, x ≠ y → (f x y = L ↔ x ∈ T ∧ y ∈ T) := by
    intro L hL
    obtain ⟨hL, g⟩ := mem_sdiff.1 hL
    simp only [P, mem_filter, hL, true_and] at g
    push Not at g
    have k : ∀ a b, a ≠ b → f a b = L → ∃ c, c ≠ a ∧ c ≠ b ∧ f a c = L := fun a b h0 e0 => by
      obtain ⟨x, y, h, e, hx, hy⟩ := g b
      rcases S h0 h (e0.trans e.symm) with rfl | rfl | rfl | rfl
      · exact ⟨y, h.symm, hy, e⟩
      · exact ⟨x, h, hx, (hs _ _).trans e⟩
      · exact absurd rfl hx
      · exact absurd rfl hy
    obtain ⟨a, b, hab, e0, -⟩ := g p
    obtain ⟨c, hca, hcb, e1⟩ := k a b hab e0
    obtain ⟨d, hdb, hda, e2⟩ := k b a hab.symm ((hs _ _).trans e0)
    obtain rfl : c = d :=
      (((S hca.symm hdb.symm (e1.trans e2.symm)).resolve_left hab).resolve_left hda.symm).resolve_left hcb
    refine ⟨{a, b, c}, card_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩, fun x y hxy => ?_⟩
    have := S hab hxy; have := S hca.symm hxy; have := S hcb.symm hxy; have := hs x y
    clear k g ha hc N S
    simp only [mem_insert, mem_singleton]
    grind
  choose! T E using this
  -- the vertices U that are no chosen center
  obtain ⟨U, u1, u2, hU⟩ : ∃ U : Finset V, #Q + 1 ≤ #U ∧ 5 ≤ #U ∧
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → f x y ∈ Q := by
    refine ⟨(P.image c)ᶜ, ?_, hG.trans (card_le_card fun v hv => mem_compl.2 fun h => ?_),
      fun x hx y hy hxy => mem_sdiff.2 ⟨Set.mem_toFinset.2 (hm x y hxy), fun h => ?_⟩⟩
    · have : #Q + #P = #C.toFinset := card_sdiff_add_card_eq_card (filter_subset _ _)
      have := card_add_card_compl (P.image c)
      have := card_image_le (s := P) (f := c)
      omega
    · obtain ⟨L, hL, rfl⟩ := mem_image.1 h
      obtain ⟨x, y, h1, h2, h3, h4⟩ :=
        ha _ (Set.mem_toFinset.1 hv) L (Set.mem_toFinset.1 (mem_filter.1 hL).1)
      exact (hc L hL x y h1 h4.symm).elim h2 h3
    · rcases hc _ h x y hxy rfl with e | e
      · exact mem_compl.1 hx (mem_image.2 ⟨_, h, e.symm⟩)
      · exact mem_compl.1 hy (mem_image.2 ⟨_, h, e.symm⟩)
  -- at least six such vertices: double counting vertex-triangle incidences
  by_cases h6 : 6 ≤ #U
  · have := card_mul_le_card_mul (fun v L => v ∈ T L) (s := U) (t := Q) (m := 3) (n := 3)
      (fun v hv => ?_) fun L hL => ?_
    · omega
    · have := card_mul_le_card_mul (fun w L => w ∈ T L) (s := U.erase v)
        (t := Q.filter (v ∈ T ·)) (m := 1) (n := 2) ?_ ?_
      · rw [card_erase_of_mem hv] at this
        exact (by omega : 3 ≤ #(Q.filter (v ∈ T ·)))
      · intro w hw
        obtain ⟨h1, h2⟩ := mem_erase.1 hw
        have h3 := hU v hv w h2 h1.symm
        have h4 := ((E _ h3).2 v w h1.symm).1 rfl
        exact one_le_card.2 ⟨f v w, (mem_bipartiteAbove _).2 ⟨mem_filter.2 ⟨h3, h4.1⟩, h4.2⟩⟩
      · intro L hL
        rw [mem_filter] at hL
        have := card_le_card (s := (U.erase v).bipartiteBelow (fun w L => w ∈ T L) L)
          (t := (T L).erase v) fun w hw => by
            rw [mem_bipartiteBelow, mem_erase] at hw
            exact mem_erase.2 ⟨hw.1.1, hw.2⟩
        rw [card_erase_of_mem hL.2, (E L hL.1).1] at this
        omega
    · rw [← (E L hL).1]
      exact card_le_card fun x hx => ((mem_bipartiteBelow _).1 hx).2
  -- exactly five: counting the colored pairs gives three triangles inside U
  have hU5 : #U = 5 := by omega
  have hf : ∀ L ∈ Q, #(U.offDiag.filter fun q => f q.1 q.2 = L) ≤ 2 + if T L ⊆ U then 4 else 0 := by
    intro L hL
    have k : ∀ W : Finset V, (∀ x ∈ U, x ∈ T L → x ∈ W) →
        #(U.offDiag.filter fun q => f q.1 q.2 = L) ≤ #W * #W - #W := fun W hW => by
      rw [← offDiag_card]
      refine card_le_card fun q hq => ?_
      simp only [mem_filter, mem_offDiag] at hq ⊢
      have := ((E L hL).2 _ _ hq.1.2.2).1 hq.2
      exact ⟨hW _ hq.1.1 this.1, hW _ hq.1.2.1 this.2, hq.1.2.2⟩
    split_ifs with h
    · have := k _ fun x _ hx => hx
      rw [(E L hL).1] at this
      omega
    · obtain ⟨z, hz, hzU⟩ := not_subset.1 h
      have := k ((T L).erase z) fun x hx hxT => mem_erase.2 ⟨fun e => hzU (e ▸ hx), hxT⟩
      rw [card_erase_of_mem hz, (E L hL).1] at this
      omega
  have hw : #U.offDiag = ∑ L ∈ Q, #(U.offDiag.filter fun q => f q.1 q.2 = L) :=
    card_eq_sum_card_fiberwise fun q hq => by
      rw [mem_coe, mem_offDiag] at hq
      exact hU _ hq.1 _ hq.2.1 hq.2.2
  have J := sum_le_sum hf
  rw [← hw, offDiag_card, hU5] at J
  simp only [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at J
  obtain ⟨A, hA, B, hB, D, hD, hAB, hAD, hBD⟩ :=
    two_lt_card.1 (by omega : 2 < #(Q.filter fun L => T L ⊆ U))
  simp only [mem_filter] at hA hB hD
  -- two triangles share at most one vertex, so three of them do not fit in five vertices
  have hi : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → #(T A ∩ T B) ≤ 1 := fun A hA B hB hAB =>
    card_le_one.2 fun x hx y hy => by
      by_contra hxy
      rw [mem_inter] at hx hy
      exact hAB ((((E A hA).2 x y hxy).2 ⟨hx.1, hy.1⟩).symm.trans (((E B hB).2 x y hxy).2 ⟨hx.2, hy.2⟩))
  have := hi _ hA.1 _ hB.1 hAB
  have := hi _ hA.1 _ hD.1 hAD
  have := hi _ hB.1 _ hD.1 hBD
  have := (E _ hA.1).1
  have := (E _ hB.1).1
  have := (E _ hD.1).1
  have := card_union_add_card_inter (T A) (T B)
  have := card_union_add_card_inter (T A ∪ T B) (T D)
  have := card_union_le (T A ∩ T D) (T B ∩ T D)
  rw [← union_inter_distrib_right] at this
  have := card_le_card (union_subset (union_subset hA.2 hB.2) hD.2)
  omega
