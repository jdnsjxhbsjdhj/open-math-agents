import OMAReductions.R_Erdos1159_erdos_1159_R2_H1_R1

open Configuration Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1159_erdos_1159_R2_H1_R1.H2 := by
  classical
  intro P L _ _ _ _ D hd
  suffices ∃ B : Finset P, B.card ≤ D.card ∧
      (∀ l : L, (B.filter (· ∈ l)).card ≤ 2) ∧
      ∀ l ∈ D, 0 < (B.filter (· ∈ l)).card by
    obtain ⟨B, -, h⟩ := this
    exact ⟨B, h⟩
  induction D using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert l D hl ih =>
    rw [card_insert_of_notMem hl] at hd ⊢
    have small := (Nat.pow_le_pow_left (Nat.le_succ D.card) 2).trans hd
    obtain ⟨B, size, cap, hit⟩ := ih small
    by_cases covered : 0 < (B.filter (· ∈ l)).card
    · refine ⟨B, size.trans (Nat.le_succ _), cap, ?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact covered
      exact hit t h
    have off : ∀ a ∈ B, a ∉ l := fun a ha hal =>
      covered (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hal⟩⟩)
    -- Each ordered pair forbids at most one point on the uncovered line.
    let bad (u : P × P) (x : P) := x ∈ l ∧ u.1 ∈ B ∧ u.1 ≠ u.2 ∧
      ∃ t : L, u.1 ∈ t ∧ u.2 ∈ t ∧ x ∈ t
    have rep : ∀ u : P × P, ∃ y : P, ∀ x, bad u x → x = y := by
      intro u
      by_cases h : ∃ y, bad u y
      · obtain ⟨y, yl, ha, ne, t, at', bt, yt⟩ := h
        refine ⟨y, ?_⟩
        rintro x ⟨xl, -, -, s, as', bs, xs⟩
        have st := (Nondegenerate.eq_or_eq as' bs at' bt).resolve_left ne
        subst s
        exact (Nondegenerate.eq_or_eq xl yl xs yt).resolve_right
          (fun e => off _ ha (e.symm ▸ at'))
      obtain ⟨y, -⟩ := Nondegenerate.exists_point (P := P) l
      exact ⟨y, fun x hx => (h ⟨x, hx⟩).elim⟩
    choose f hf using rep
    have count : (univ.filter (fun x : P => x ∈ l)).card =
        ProjectivePlane.order P L + 1 := by
      rw [← ProjectivePlane.pointCount_eq P l, pointCount, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    have room : ((B ×ˢ B).image f).card < (univ.filter (fun x : P => x ∈ l)).card := by
      rw [count]
      apply Nat.lt_succ_of_le
      apply card_image_le.trans
      rw [card_product, ← pow_two]
      exact (Nat.pow_le_pow_left size 2).trans small
    obtain ⟨x, hx, fresh⟩ := exists_mem_notMem_of_card_lt_card room
    refine ⟨insert x B, (card_insert_le ..).trans (Nat.succ_le_succ size), ?_, ?_⟩
    · intro t
      by_cases xt : x ∈ t
      · have low : (B.filter (· ∈ t)).card ≤ 1 := by
          by_contra! high
          obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp high
          obtain ⟨ab, at'⟩ := mem_filter.mp ha
          obtain ⟨bb, bt⟩ := mem_filter.mp hb
          exact fresh (mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ab, bb⟩,
            (hf (a,b) x ⟨(mem_filter.mp hx).2, ab, ne, t, at', bt, xt⟩).symm⟩)
        rw [filter_insert, if_pos xt]
        exact (card_insert_le ..).trans (Nat.succ_le_succ low)
      rw [filter_insert, if_neg xt]
      exact cap t
    · intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_insert_self .., (mem_filter.mp hx).2⟩⟩
      exact (hit t h).trans_le (card_le_card (filter_subset_filter _ (subset_insert ..)))
