import OMAReductions.R_Erdos159_erdos_159_R2_H2_R2

open scoped Classical
open Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R2_H2_R2.H1 := by
  intro m G B k
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    intro deg
    rcases B.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · subst B
      exact ⟨∅, by simp⟩
    let C := insert x (B.filter (G.Adj x))
    let R := B \ C
    have xc : x ∈ C := mem_insert_self _ _
    have sub : R ⊆ B := sdiff_subset
    have lt : R ⊂ B := ⟨sub, fun e => (mem_sdiff.mp (e hx)).2 xc⟩
    obtain ⟨I,hi,ind,bound⟩ := ih R lt (fun y hy =>
      (card_le_card (filter_subset_filter (G.Adj y) sub)).trans (deg y (sub hy)))
    have fresh : x ∉ I := fun h => (mem_sdiff.mp (hi h)).2 xc
    have cross : ∀ y ∈ I, ¬ G.Adj x y := by
      intro y hy adj
      obtain ⟨yb,yc⟩ := mem_sdiff.mp (hi hy)
      exact yc (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨yb,adj⟩)))
    refine ⟨insert x I, insert_subset hx (hi.trans sub), ?_, ?_⟩
    · rw [isIndepSet_iff, coe_insert]
      intro a ha b hb ne
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (ne rfl).elim
      · exact cross _ hb
      · exact fun e => cross _ ha e.symm
      · exact ind ha hb ne
    · rw [card_insert_of_notMem fresh, Nat.mul_succ]
      have small : C.card ≤ k + 1 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ (deg x hx))
      exact (show B.card ≤ R.card + C.card from card_le_card_sdiff_add_card).trans
        (Nat.add_le_add bound small)
