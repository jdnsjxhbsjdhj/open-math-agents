import OMAStatements.S_arxiv_2103_00094

open CategoryTheory Category MonoidalCategory Limits OMA.S_arxiv_2103_00094

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00094.main := by
  intro k _ C _ _ _ _ _ _ _ _ _ _ _ U V p _ f h
  obtain ⟨hn, _, hd⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro hf
    apply hn
    simp [hf]
  · unfold leftLeg rightLeg
    simp only [assoc]
    rw [← leftUnitor_naturality f, ← rightUnitor_naturality f,
      ← tensorHom_def_assoc, ← tensorHom_def'_assoc, unitors_equal]
  · intro Y a ha
    have hl : (p ⊗ₘ p) ≫ leftLeg f = leftLeg (p ≫ f) ≫ p := by
      unfold leftLeg
      rw [assoc, tensorHom_comp_whiskerRight_assoc, ← leftUnitor_naturality p,
        ← tensorHom_def_assoc]
    have hr : (p ⊗ₘ p) ≫ rightLeg f = rightLeg (p ≫ f) ≫ p := by
      unfold rightLeg
      rw [assoc, tensorHom_comp_whiskerLeft_assoc, ← rightUnitor_naturality p,
        ← tensorHom_def'_assoc]
    have hpa : leftLeg (p ≫ f) ≫ (p ≫ a) = rightLeg (p ≫ f) ≫ (p ≫ a) := by
      rw [← assoc, ← hl, ← assoc, ← hr, assoc, assoc, ha]
    obtain ⟨b, hb, huniq⟩ := hd (p ≫ a) hpa
    refine ⟨b, (cancel_epi p).mp ?_, ?_⟩
    · simpa only [assoc] using hb
    · intro b' hb'
      apply huniq b'
      rw [assoc, hb']
