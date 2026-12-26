import OMAStatements.S_mo_208468

open OMA.S_mo_208468

theorem OMA.solution : type_of% @OMA.S_mo_208468.main := by
  have formula : ∀ μ lam : Weight, IsDominantAlgebraic μ →
      IsCohomological μ lam → IsHolomorphicDS lam →
      lam = Weight.add μ rho ∧ blattnerParam lam = ⟨μ.w1 + 3, μ.w2 + 3⟩ := by
    intro μ lam hμ hc hh
    obtain ⟨h₁, h₂⟩ := hμ
    obtain ⟨_, ⟨a, b, c⟩, hw⟩ := hc
    obtain ⟨⟨_, hlt⟩, hp⟩ := hh
    have he : lam = Weight.add μ rho := by
      cases a <;> cases b <;> cases c
      · exact hw
      all_goals
        simp only [WeylC2.act, Weight.add, rho, Weight.mk.injEq] at hw
        omega
    refine ⟨he, ?_⟩
    rw [he]
    simp only [blattnerParam, Weight.add, rho, rhoNMinusRhoC, Int.add_assoc]
    <;> rfl
  refine ⟨?_, formula, ?_⟩
  · intro μ hμ
    have hh : IsHolomorphicDS (Weight.add μ rho) := by
      obtain ⟨h₁, h₂⟩ := hμ
      simp only [IsHolomorphicDS, IsDiscreteSeriesParam, IsRegularC2, Weight.add, rho]
      omega
    refine ⟨Weight.add μ rho, ⟨⟨hh.1, ⟨false, false, false⟩, rfl⟩, hh⟩, ?_⟩
    intro lam h
    exact (formula μ lam hμ h.1 h.2).1
  · intro lam hc hh
    exact formula ⟨0, 0⟩ lam (by unfold IsDominantAlgebraic; exact ⟨by decide, by decide⟩) hc hh
