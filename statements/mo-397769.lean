import Mathlib

namespace OMA.S_mo_397769

/- Split trace descent for degree-one Čech cochains. Compatible additive traces multiplying pullbacks by d descend a primitive when d acts invertibly downstairs. No trace existence, acyclicity criterion or general perfectoid affineness assertion is assumed as a conclusion. -/

theorem main :
    ∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B]
      [AddCommGroup C] [AddCommGroup D] (δ : A →+ B) (ε : C →+ D)
      (pull : B →+ D) (t₀ : C →+ A) (t₁ : D →+ B) (d : ℕ),
      (∀ x, δ (t₀ x) = t₁ (ε x)) → (∀ y, t₁ (pull y) = d • y) →
      Function.Surjective (fun a : A => d • a) →
      Function.Injective (fun b : B => d • b) →
      ∀ y, (∃ x, ε x = pull y) → ∃ a, δ a = y := by
  sorry

end OMA.S_mo_397769
