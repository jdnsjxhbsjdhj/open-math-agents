import OMAReductions.R_Erdos151_erdos_151_R2_H2_R2

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R2.H1 := by
  intro m d G S hdeg hcover huniq
  -- Count the edge to a unique neighbor in S a second time.
  let single (x a : Fin m) : Prop := ∀ b ∈ S, G.Adj x b → b = a
  have lower (x : Fin m) (hx : x ∈ Sᶜ) :
      2 ≤ (S.bipartiteAbove G.Adj x).card + (S.bipartiteAbove single x).card := by
    by_cases h : 1 < (S.bipartiteAbove G.Adj x).card
    · omega
    obtain ⟨a, ha, hxa⟩ := hcover x (mem_compl.mp hx)
    have edge : a ∈ S.bipartiteAbove G.Adj x :=
      (mem_bipartiteAbove _).mpr ⟨ha, hxa⟩
    have extra : a ∈ S.bipartiteAbove single x := by
      refine (mem_bipartiteAbove _).mpr ⟨ha, ?_⟩
      intro b hb hxb
      exact card_le_one.mp (le_of_not_gt h) b ((mem_bipartiteAbove _).mpr ⟨hb, hxb⟩) a edge
    exact Nat.add_le_add (card_pos.mpr ⟨a, edge⟩) (card_pos.mpr ⟨a, extra⟩)
  have upper (a : Fin m) (ha : a ∈ S) :
      (Sᶜ.bipartiteBelow G.Adj a).card + (Sᶜ.bipartiteBelow single a).card ≤ d + 1 := by
    apply Nat.add_le_add
    · refine le_trans (card_le_card ?_) (hdeg a)
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, ((mem_bipartiteBelow _).mp hx).2.symm⟩
    · apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxs, hxa⟩ := (mem_bipartiteBelow _).mp hx
      obtain ⟨hys, hya⟩ := (mem_bipartiteBelow _).mp hy
      exact huniq a ha x (mem_compl.mp hxs) y (mem_compl.mp hys) hxa hya
  have cut : Sᶜ.card * 2 ≤ S.card * (d + 1) := by
    calc
      _ = ∑ _x ∈ Sᶜ, (2 : ℕ) := by simp
      _ ≤ ∑ x ∈ Sᶜ, ((S.bipartiteAbove G.Adj x).card +
          (S.bipartiteAbove single x).card) := sum_le_sum lower
      _ = ∑ a ∈ S, ((Sᶜ.bipartiteBelow G.Adj a).card +
          (Sᶜ.bipartiteBelow single a).card) := by
        rw [sum_add_distrib, sum_add_distrib,
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj,
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow single]
      _ ≤ ∑ _a ∈ S, (d + 1) := sum_le_sum upper
      _ = _ := by simp
  have size := card_add_card_compl S
  rw [Fintype.card_fin] at size
  rw [Nat.mul_add] at cut ⊢
  omega
