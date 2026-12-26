import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2

/-! Bounds the number of four-point lines meeting a secant of the five marked points at a point of the configuration. -/

open OMA.R_Erdos101_erdos_101_R9_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  intro V S L inc bad hs h5 hn hi hc hu hw
  let pencil := fun p => L.filter fun w => inc w p
  have pencil_bound (p) (hp : p ∈ V) : (pencil p).card ≤ V.card := by
    let both := fun q => (pencil p).filter fun w => inc w q
    have cover : pencil p ⊆ (V.erase p).biUnion both := by
      intro w h
      have hcard := (hw w (Finset.mem_filter.mp h).1).2.1
      obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (a := p) (show 1 < (V.filter (inc w)).card by omega)
      obtain ⟨hq, hwq⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩,
        Finset.mem_filter.mpr ⟨h, hwq⟩⟩
    apply (Finset.card_le_card cover).trans
    have bound (q) (hq : q ∈ V.erase p) : (both q).card ≤ 1 := by
      obtain ⟨hne, hqV⟩ := Finset.mem_erase.mp hq
      apply Finset.card_le_one.mpr
      intro w hw' z hz'
      simp only [both, pencil, Finset.mem_filter] at hw' hz'
      obtain ⟨⟨hwL, hwp⟩, hwq⟩ := hw'
      obtain ⟨⟨hzL, hzp⟩, hzq⟩ := hz'
      obtain ⟨t, ht⟩ := central_plane_unique_of_indep_pair (hn p hp)
        (hi q hqV p hp hne) (hw z hzL).1 hwq hwp hzq hzp
      by_contra h
      exact hu w hwL z hzL h t ht
    exact (Finset.card_biUnion_le_card_mul _ _ 1 bound).trans
      (by simpa using Finset.card_le_card (Finset.erase_subset p V))
  let lines := fun (T : Finset (Fin 3 → ℝ)) (l : Fin 3 → ℝ) =>
    l ≠ 0 ∧ ∀ a ∈ T, inc l a
  let normal := fun T => if h : ∃ l, lines T l then h.choose else 0
  have spec {T} (h : ∃ l, lines T l) : lines T (normal T) := by
    simpa [normal, h] using h.choose_spec
  let points := fun T => if ∃ l, lines T l then V.filter (inc (normal T)) else ∅
  let P := (S.powersetCard 2).biUnion points
  have size : P.card ≤ 40 := by
    apply (Finset.card_biUnion_le_card_mul _ _ 4 ?_).trans
    · rw [Finset.card_powersetCard, h5]
      decide
    · intro T _
      unfold points
      split
      · exact hc _ (spec ‹_›).1
      · simp
  have cover : L ⊆ P.biUnion pencil := by
    intro w hwL
    obtain ⟨a, ha, b, hb, hab, l, hl, hla, hlb, p, hp, hlp, hwp⟩ := (hw w hwL).2.2
    let T : Finset (Fin 3 → ℝ) := {a,b}
    have hex : ∃ z, lines T z := ⟨l, hl, by simp [T, hla, hlb]⟩
    have hnorm := (spec hex).2
    obtain ⟨t, ht⟩ := central_plane_unique_of_indep_pair (hn b (hs hb))
      (hi a (hs ha) b (hs hb) hab) hl (hnorm a (by simp [T]))
      (hnorm b (by simp [T])) hla hlb
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_biUnion.mpr ⟨T, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨hwL, hwp⟩⟩
    · simp [Finset.mem_powersetCard, T, hab, Finset.insert_subset_iff, ha, hb]
    · simp only [points, if_pos hex, Finset.mem_filter]
      refine ⟨hp, ?_⟩
      dsimp [inc] at hlp ⊢
      rw [ht]
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination t * hlp
  apply (Finset.card_le_card cover).trans
  apply (Finset.card_biUnion_le_card_mul _ _ V.card ?_).trans (Nat.mul_le_mul_right _ size)
  intro p hp
  obtain ⟨T, _, h⟩ := Finset.mem_biUnion.mp hp
  apply pencil_bound
  unfold points at h
  split at h
  · exact (Finset.mem_filter.mp h).1
  · simp at h
