import OMAReductions.R_Erdos162_erdos_162_R1_H2_R2

open Erdos162

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R2.H1 := by
  intro α _ _ m n hmn
  change F m α ≤ F n α
  unfold F
  refine le_csInf ⟨n + 1, fun _ => true, isBalancedAbove_succ n α _⟩ ?_
  rintro k ⟨c, hc⟩
  let f : Fin m ↪ Fin n := Fin.castLEEmb hmn
  refine Nat.sInf_le ⟨c ∘ f.sym2Map, ?_⟩
  intro H hH b
  have hcount : colourEdgeCount c (H.map f) b = colourEdgeCount (c ∘ f.sym2Map) H b := by
    unfold colourEdgeCount
    rw [Finset.sym2_map, Finset.filter_map, Finset.card_map]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro e _
    exact and_congr (not_congr (Sym2.isDiag_map f.injective)) Iff.rfl
  have h := hc (H.map f) (by rwa [Finset.card_map]) b
  rwa [Finset.card_map, hcount] at h
