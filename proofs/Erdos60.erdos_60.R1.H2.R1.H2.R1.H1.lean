import OMAReductions.R_Erdos60_erdos_60_R1_H2_R1_H2_R1

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R1_H2_R1_H2_R1.H1 := by
  intro n G J _ _ _ hfree hlower hG
  have hupper : J.edgeFinset.card ≤ extremalNumber n (cycleGraph 4) := by
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree
  refine ⟨le_antisymm hupper hlower, ?_⟩
  by_contra h
  have hle : G ≤ J := fun a b hab => by
    by_contra hn
    exact h ⟨a, b, hab, hn⟩
  have bound := (Finset.card_le_card (edgeFinset_mono hle)).trans hupper
  rw [hG] at bound
  exact Nat.not_succ_le_self _ bound
