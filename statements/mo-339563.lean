import Mathlib

namespace OMA.S_mo_339563

theorem main : ∀ (A₁ A₂ A₃ B₁ B₂ B₃ : Type) [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
    (d₁ : A₁ →+ A₂) (d₂ : A₂ →+ A₃) (e₁ : B₁ →+ B₂) (e₂ : B₂ →+ B₃)
    (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (f₃ : A₃ →+ B₃),
    d₂.comp d₁ = 0 → e₂.comp e₁ = 0 → f₂.comp d₁ = e₁.comp f₁ → f₃.comp d₂ = e₂.comp f₂ →
    (((∀ a, d₂ a = 0 → f₂ a ∈ e₁.range → a ∈ d₁.range) ∧
        (∀ b, e₂ b = 0 → ∃ a, d₂ a = 0 ∧ b - f₂ a ∈ e₁.range)) ↔
      ((∀ ψ : B₂ →+ AddCircle (1 : ℚ), ψ.comp e₁ = 0 → (∃ χ : A₃ →+ AddCircle (1 : ℚ), ψ.comp f₂ = χ.comp d₂) →
          ∃ χ : B₃ →+ AddCircle (1 : ℚ), ψ = χ.comp e₂) ∧
        (∀ φ : A₂ →+ AddCircle (1 : ℚ), φ.comp d₁ = 0 → ∃ ψ : B₂ →+ AddCircle (1 : ℚ), ψ.comp e₁ = 0 ∧
          ∃ χ : A₃ →+ AddCircle (1 : ℚ), φ - ψ.comp f₂ = χ.comp d₂))) := by
  sorry

end OMA.S_mo_339563
