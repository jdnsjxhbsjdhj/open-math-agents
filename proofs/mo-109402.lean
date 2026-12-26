import OMAStatements.S_mo_109402

open OMA.S_mo_109402 DualNumber

theorem OMA.solution : type_of% @OMA.S_mo_109402.main := by
  intro p k _ _
  have hp : (p : DualNumber k) = 0 := by
    rw [show (p : DualNumber k) = TrivSqZeroExt.inl (p : k) by
      exact map_natCast (TrivSqZeroExt.inlHom k k) p]
    simp [CharP.cast_eq_zero k p]
  refine ⟨hp, ?_, ?_, ?_⟩
  · intro D _ _ P₁ P₂ x _
    rw [hp, zero_smul]
    exact P₂.zero_mem
  · intro α β γ δ a b
    dsimp only [hodgeLift]
    constructor
    · rintro ⟨c, hc⟩
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg Prod.snd hc
      have hf1 : c.fst = α := by
        have := congrArg TrivSqZeroExt.fst h1
        simpa using this.symm
      have hg : γ = 0 := by
        have := congrArg TrivSqZeroExt.fst h2
        simpa using this
      have hs : δ * a = α * b := by
        have := congrArg TrivSqZeroExt.snd h2
        simp [hf1] at this
        simpa [mul_comm] using this
      exact ⟨hg, hs⟩
    · rintro ⟨rfl, hda⟩
      refine ⟨TrivSqZeroExt.inl α + TrivSqZeroExt.inr (β * a), ?_⟩
      ext <;> simp [mul_comm, hda]
  · intro a b
    dsimp only [hodgeLift]
    constructor
    · rintro ⟨c, hc⟩
      have h1 := congrArg Prod.fst hc
      have h2 := congrArg Prod.snd hc
      have hf1 : c.fst = 1 := by
        have := congrArg TrivSqZeroExt.fst h1
        simpa using this.symm
      have := congrArg TrivSqZeroExt.snd h2
      simpa [hf1] using this
    · rintro rfl
      exact ⟨1, by simp⟩
