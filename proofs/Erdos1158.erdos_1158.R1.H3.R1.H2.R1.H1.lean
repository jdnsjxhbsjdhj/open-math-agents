import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R1_H2_R1.H1 := by
  classical
  intro v n t r hv _ht hr E hu C hc
  let a₀ : Fin t → Fin r := fun _ => ⟨0, hr⟩
  let cut := fun f : Fin t × Fin r ↪ Fin v =>
    Finset.univ.image fun i => f (i, a₀ i)
  let D := E \ C.image cut
  let j : Fin v ↪ Fin n := Fin.castLEEmb hv
  let J : Finset (Fin v) ↪ Finset (Fin n) := ⟨Finset.map j, Finset.map_injective j⟩
  have bound : E.card - C.card ≤ (D.map J).card := by
    rw [Finset.card_map]
    exact (Nat.sub_le_sub_left Finset.card_image_le _).trans (Finset.le_card_sdiff _ _)
  refine bound.trans ?_
  unfold Hypergraph.partiteExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  letI : DecidablePred (fun H : Finset (Finset (Fin n)) => ¬ H.ContainsCompletePartiteHypergraph t r) := fun _ => Classical.propDecidable _
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
  · intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp he
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    exact (Finset.card_map j).trans (hu s (Finset.mem_sdiff.mp hs).1)
  · rintro ⟨f, hf⟩
    -- Each vertex lies on a transversal, so it comes from the original ground set.
    have lift : ∀ x, ∃ y, j y = f x := by
      rintro ⟨i, k⟩
      obtain ⟨s, _, hs⟩ := Finset.mem_map.mp (hf (fun _ => k))
      have h : f (i, k) ∈ s.map j := by
        change f (i, k) ∈ J s
        rw [hs]
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
      exact ⟨y, hy⟩
    choose g hg using lift
    let p : Fin t × Fin r ↪ Fin v := ⟨g, by
      intro x y h
      apply f.injective
      rw [← hg x, ← hg y, h]⟩
    have hp (a : Fin t → Fin r) : (Finset.univ.image fun i => p (i, a i)) ∈ D := by
      obtain ⟨s, hs, he⟩ := Finset.mem_map.mp (hf a)
      have eq : s = Finset.univ.image fun i => p (i, a i) := by
        apply J.injective
        rw [he]
        change _ = Finset.map j (Finset.univ.image fun i => g (i, a i))
        rw [Finset.map_eq_image, Finset.image_image]
        exact Finset.image_congr (fun i _ => (hg (i, a i)).symm)
      exact eq ▸ hs
    have hC := hc p fun a => (Finset.mem_sdiff.mp (hp a)).1
    exact (Finset.mem_sdiff.mp (hp a₀)).2 (Finset.mem_image.mpr ⟨p, hC, rfl⟩)
