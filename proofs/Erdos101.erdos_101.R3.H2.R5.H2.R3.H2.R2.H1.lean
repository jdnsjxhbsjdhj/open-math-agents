import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2.H1 := by
  classical
  intro U A p d hp hd hs
  induction U using Finset.strongInductionOn generalizing A with
  | _ U ih =>
    have ha : 0 < (A.card : ℝ) := lt_of_le_of_lt (by positivity) hs
    by_cases h : ∀ L ∈ A, ∀ i,
        d < ((A.filter (fun M => ∃ j, p M j = p L i)).card : ℝ)
    · exact ⟨A, Finset.Subset.rfl, Finset.card_pos.mp (by exact_mod_cast ha), h⟩
    push_neg at h
    obtain ⟨L, hL, i, hl⟩ := h
    let x := p L i
    let f := fun M => ∃ j, p M j = x
    let C := A.filter (fun M => ¬ f M)
    have hx : x ∈ U := hp L hL i
    have hc : ((A.filter f).card : ℝ) + C.card = A.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) f
    have he : ((U.erase x).card : ℝ) + 1 = U.card := by
      exact_mod_cast Finset.card_erase_add_one hx
    change ((A.filter f).card : ℝ) ≤ d at hl
    have hs' : d * ((U.erase x).card : ℝ) < C.card := by
      rw [← he] at hs
      linarith
    have hm : ∀ M ∈ C, ∀ j, p M j ∈ U.erase x := by
      intro M hM j
      obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hM
      exact Finset.mem_erase.mpr ⟨fun e => hn ⟨j, e⟩, hp M ha j⟩
    obtain ⟨B, hb, hB⟩ := ih _ (Finset.erase_ssubset hx) C hm hs'
    exact ⟨B, hb.trans (Finset.filter_subset _ _), hB⟩
