import OMAStatements.S_mo_497979
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_497979.main := by
  intro K V₀ V₁ V₂ V₃ V₄ _ _ _ _ _ _ _ _ _ _ _ P₀ P₁ P₂ P₃ P₄ f₁ g₁ f₂ g₂ f₃ g₃ f₄ g₄ h1 h2 h3 h4
  refine ⟨fun x y ↦ ?_, fun hnd g₁' hg₁' ↦ ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [h1, h2, h3, h4]
  · ext x
    exact hnd (g₁' x) (g₁ x) fun w ↦ by rw [hg₁', h1]
