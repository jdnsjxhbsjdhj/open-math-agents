import Mathlib

/-!
# Nonconstant Morphisms `C → ℙ¹ → X` and Plane-Curve Genus Gaps

Source: https://mathoverflow.net/questions/401049 (question body part (0)
composing `C → ℙ¹ → X`, and comment [3] noting that most curves cannot embed
into `ℙ²`).

This statement formalizes:
1. Composition of nonconstant maps: if `f : C → P` is surjective and `g : P → X`
   is nonconstant (`∃ p₁ p₂, g p₁ ≠ g p₂`), then `g ∘ f : C → X` is nonconstant.
   Likewise, if `f : C → P` is nonconstant and `g : P → X` is injective, then
   `g ∘ f` is nonconstant.
2. Plane-curve genus gaps: for the smooth plane-curve genus function
   `g(d) := (d - 1) * (d - 2) / 2`, NO degree `d : ℕ` achieves genus `2`, `4`,
   or `5` (so no smooth projective curve of genus `2`, `4`, or `5` admits a
   closed immersion into `ℙ²`).

What is not formalized: Mori's bend-and-break theorem, deformation of morphisms
from positive-genus curves into Fano threefolds, or Jason Starr's positive
answer to (2) for `dim X ≥ 3`.

Credit: @yhay81
-/

namespace OMA.S_mo_401049

theorem main : (∀ (C P X : Type) (f : C → P) (g : P → X), (Function.Surjective f → (∃ p₁ p₂ : P, g p₁ ≠ g p₂) → ∃ c₁ c₂ : C, g (f c₁) ≠ g (f c₂)) ∧ ((∃ c₁ c₂ : C, f c₁ ≠ f c₂) → Function.Injective g → ∃ c₁ c₂ : C, g (f c₁) ≠ g (f c₂))) ∧ (∀ d : ℕ, (d - 1) * (d - 2) / 2 ≠ 2 ∧ (d - 1) * (d - 2) / 2 ≠ 4 ∧ (d - 1) * (d - 2) / 2 ≠ 5) := by sorry

end OMA.S_mo_401049
