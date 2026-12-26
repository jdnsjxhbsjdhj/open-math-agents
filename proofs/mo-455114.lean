import OMAStatements.S_mo_455114

open OMA.S_mo_455114

theorem OMA.solution : type_of% @OMA.S_mo_455114.main := by
  intro G C H _ _ _ _ _ _ cl equiv
  have transfer (h : H) (fixed : ∀ g : G, g • h = h) (pre : ∃ c, cl c = h) :
      ∃ c : C, (∀ g : G, g • c = c) ∧ cl c = Fintype.card G • h := by
    obtain ⟨c, hc⟩ := pre
    refine ⟨∑ g : G, g • c, ?_, ?_⟩
    · intro a
      rw [Finset.smul_sum]
      simp only [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft a) (fun g : G => g • c)
    · simp [map_sum, equiv, hc, fixed]
  refine ⟨transfer, ?_⟩
  intro surj div h fixed
  obtain ⟨k, hk, e⟩ := div h fixed
  obtain ⟨c, hc, he⟩ := transfer k hk (surj k)
  exact ⟨c, hc, he.trans e⟩
