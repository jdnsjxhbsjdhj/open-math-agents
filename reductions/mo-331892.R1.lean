import OMAStatements.S_mo_331892

-- Credit: @bigdegenenergy
namespace OMA.R_mo_331892_R1

open OMA.S_mo_331892

/-- The quadratic-unit spectral family. The monic polynomial has integral trace
and constant term ±1; irrationality ensures that the unit has degree two. -/
def H1 : Prop :=
  ∀ (r : ℚ) (u : ℝ) (a b : ℤ), 1 < u → Irrational u →
    (b = 1 ∨ b = -1) → u ^ 2 - (a : ℝ) * u + (b : ℝ) = 0 →
    InPeriodField (((1 / 4 + ((r : ℝ) * Real.pi / Real.log u) ^ 2 : ℝ) : ℂ))

/-- The remaining spectral assertion, with precisely that family excluded. -/
def H2 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (χ : DirichletCharacter ℂ N) (eigenvalue : ℂ) (f : ℂ → ℂ),
    IsMaassCuspForm N χ eigenvalue f →
    (¬ ∃ (r : ℚ) (u : ℝ) (a b : ℤ), 1 < u ∧ Irrational u ∧
      (b = 1 ∨ b = -1) ∧ u ^ 2 - (a : ℝ) * u + (b : ℝ) = 0 ∧
      eigenvalue = (((1 / 4 + ((r : ℝ) * Real.pi / Real.log u) ^ 2 : ℝ) : ℂ))) →
    InPeriodField eigenvalue

theorem main : H1 → H2 → type_of% @OMA.S_mo_331892.main := by
  classical
  intro h₁ h₂ N hN χ eigenvalue f hf
  by_cases h : ∃ (r : ℚ) (u : ℝ) (a b : ℤ), 1 < u ∧ Irrational u ∧
      (b = 1 ∨ b = -1) ∧ u ^ 2 - (a : ℝ) * u + (b : ℝ) = 0 ∧
      eigenvalue = (((1 / 4 + ((r : ℝ) * Real.pi / Real.log u) ^ 2 : ℝ) : ℂ))
  · obtain ⟨r, u, a, b, hu, hirr, hb, hroot, rfl⟩ := h
    exact h₁ r u a b hu hirr hb hroot
  · exact h₂ N hN χ eigenvalue f hf h

end OMA.R_mo_331892_R1
