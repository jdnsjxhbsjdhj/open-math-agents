import OMAStatements.S_mo_239913

open OMA.S_mo_239913
open Set

theorem OMA.solution : type_of% @OMA.S_mo_239913.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ _ _ _ _ _
    have hcont : Continuous (actionMap G H) :=
      (continuous_fst.smul continuous_snd).prodMk continuous_snd
    refine ⟨hcont, ?_, ?_, ?_⟩
    · intro C hC
      let lift : G × (H × H) → G × H := fun p => (p.1, p.2.2)
      have hlift : Continuous lift := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
      have hgraph : IsClosed {p : G × (H × H) | actionMap G H (lift p) = p.2} :=
        isClosed_eq (hcont.comp hlift) continuous_snd
      have hc := isClosedMap_snd_of_compactSpace _ (hC.preimage hlift |>.inter hgraph)
      convert hc using 1
      ext q
      constructor
      · rintro ⟨⟨g, x⟩, hx, rfl⟩
        exact ⟨(g, actionMap G H (g, x)), ⟨hx, rfl⟩, rfl⟩
      · rintro ⟨⟨g, q'⟩, ⟨hx, he⟩, rfl⟩
        exact ⟨lift (g, q'), hx, he⟩
    · intro q
      apply (isCompact_univ.prod (isCompact_singleton (x := q.2))).of_isClosed_subset
        (isClosed_singleton.preimage hcont)
      intro p hp
      exact ⟨mem_univ _, congrArg Prod.snd (show actionMap G H p = q from hp)⟩
    · intro x
      apply isCompact_univ.of_isClosed_subset _ (subset_univ _)
      exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
  · intro G H _ _ _ hH hG
    obtain ⟨x⟩ := hH
    refine ⟨x, fun hc => hG ⟨?_⟩⟩
    have hi : Prod.fst '' ((fun p : G × H => (p.2, p.2)) ⁻¹' {(x, x)}) = univ := by
      apply eq_univ_of_forall
      intro g
      exact ⟨(g, x), rfl, rfl⟩
    rw [← hi]
    exact hc.image continuous_fst
  · refine ⟨?_, ?_⟩
    · intro x hx u hu
      apply Units.ext
      exact mul_right_cancel₀ hx (hu.trans (one_mul x).symm)
    · intro h
      let C : Set (ℝˣ × ℝ) := {p | (p.1 : ℝ) * p.2 = 1}
      have hC : IsClosed C :=
        isClosed_eq ((Units.continuous_val.comp continuous_fst).mul continuous_snd)
          continuous_const
      have hc := h C hC
      let f : ℝ → ℝ × ℝ := fun x => (1, x)
      have hf : Continuous f := continuous_const.prodMk continuous_id
      have hs : f ⁻¹' ((fun p : ℝˣ × ℝ => ((p.1 : ℝ) * p.2, p.2)) '' C) = {0}ᶜ := by
        ext x
        change (∃ p ∈ C, ((p.1 : ℝ) * p.2, p.2) = (1, x)) ↔ x ≠ 0
        constructor
        · rintro ⟨⟨u, y⟩, _, he⟩ rfl
          have hy : y = 0 := congrArg Prod.snd he
          have hu : (u : ℝ) * y = 1 := congrArg Prod.fst he
          simp [hy] at hu
        · intro hx
          have hi : x⁻¹ ≠ 0 := inv_ne_zero hx
          have he : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
          exact ⟨(Units.mk0 x⁻¹ hi, x), he, Prod.ext he rfl⟩
      have hz := hc.preimage hf
      rw [hs] at hz
      have ho : IsOpen ({(0 : ℝ)} : Set ℝ) := by simpa only [compl_compl] using hz.isOpen_compl
      exact (not_isOpen_singleton (0 : ℝ)) ho
