import Mathlib

/-!
Source: https://mathoverflow.net/questions/177963
Credit: @Kay0k1

Degree-one comparison via additive characters. For a surjection to the component group with p-divisible kernel, pullback bijects all characters into any abelian group killed by p. This models the degree-one dual comparison only. The component hypothesis and identification with classifying-space cohomology are external.
-/

namespace OMA.S_mo_177963

theorem main :
  ∀ (G Q V : Type) [Group G] [Group Q] [AddCommGroup V]
    (p : ℕ) (π : G →* Q), Function.Surjective π →
    (∀ g, π g = 1 → ∃ h, h ^ p = g) → (∀ v : V, p • v = 0) →
    ∀ χ : G → V, (∀ x y, χ (x * y) = χ x + χ y) →
    ∃! ψ : Q → V, (∀ x y, ψ (x * y) = ψ x + ψ y) ∧ ∀ g, ψ (π g) = χ g := by
  sorry

end OMA.S_mo_177963
